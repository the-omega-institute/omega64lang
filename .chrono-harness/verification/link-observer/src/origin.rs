use crate::process::{Runner, argv, encoded, write_record};
use crate::{Result, policy};
use serde_json::{Value, json};
use std::fs;
use std::path::Path;

pub fn checkout(runner: &dyn Runner, expected: Option<&str>) -> Result<String> {
    let (rc, stdout) = runner.invoke(
        &argv(&["git", "rev-parse", "--verify", "HEAD"]),
        None,
        None,
        None,
    )?;
    if rc != 0 {
        return Err(format!("git rev-parse --verify HEAD returned {rc}").into());
    }
    let commit = std::str::from_utf8(&stdout)?.trim();
    if !policy::checkout_oid(commit.as_bytes()) {
        return Err(format!("invalid template checkout commit: {commit:?}").into());
    }
    if let Some(requested) = expected {
        if requested != commit {
            return Err(format!("template checkout is {commit}, expected {requested}").into());
        }
    }
    Ok(commit.to_owned())
}

pub fn snapshot(runner: &dyn Runner, commit: &str) -> Result<Value> {
    let entry = ".chrono-harness/config.json";
    let start = json!({"mode":"config","config":entry,"base":commit,"candidate":commit});
    let request = json!({"op":"registry-snapshot","endpoint":"candidate"});
    let mut body = encoded(runner, &start, false)?;
    body.push(b'\n');
    body.extend(encoded(runner, &request, false)?);
    body.push(b'\n');
    let (rc, stdout) = runner.invoke(
        &argv(&["chrono-harness", "git-facts-v1"]),
        None,
        Some(&body),
        None,
    )?;
    if rc != 0 {
        return Err(format!("git-facts-v1 returned {rc}").into());
    }
    let replies = std::str::from_utf8(&stdout)?
        .lines()
        .map(serde_json::from_str)
        .collect::<serde_json::Result<Vec<Value>>>()?;
    if replies.len() != 2 || replies.iter().any(|reply| reply.get("Ok").is_none()) {
        return Err("expected two successful git-facts-v1 replies".into());
    }
    Ok(replies.into_iter().nth(1).unwrap()["Ok"].take())
}

pub fn check(runner: &dyn Runner, output: &Path, mut endpoint: Value) -> Result<()> {
    let entry = ".chrono-harness/config.json";
    let effective = endpoint["effective_path"]
        .as_str()
        .ok_or("missing effective_path")?
        .to_owned();
    let docs = &mut endpoint["values"];
    let rows = docs[&effective]["environment"]["inputs"]
        .as_array()
        .ok_or("missing environment inputs")?;
    let Some(index) = rows.iter().position(|row| row["id"] == "proof-link-cc") else {
        return write_record(
            runner,
            &output.join("compiler-origin.json"),
            &json!({"registered":false}),
        );
    };
    for (name, expected) in [("compiler-origin", 0), ("compiler-changed-digest", 2)] {
        let row = &mut docs[&effective]["environment"]["inputs"][index];
        if expected == 2 {
            let digest = row["sha256"].as_str().ok_or("invalid compiler digest")?;
            let first = *digest.as_bytes().first().ok_or("empty compiler digest")?;
            let suffix = digest.get(1..).ok_or("invalid compiler digest")?;
            row["sha256"] =
                format!("{}{suffix}", char::from(policy::replacement_digit(first))).into();
        }
        write_record(runner, &output.join(format!("{name}.input.json")), row)?;
        let request = json!({"config":entry,"documents":docs,"required":["proof-link-cc"]});
        let stdout = output.join(format!("{name}.stdout"));
        let stderr = output.join(format!("{name}.stderr"));
        let (rc, _) = runner.invoke(
            &argv(&["chrono-judge-registration", "capture-plan-v1"]),
            None,
            Some(&encoded(runner, &request, false)?),
            Some((&stdout, &stderr)),
        )?;
        write_record(
            runner,
            &output.join(format!("{name}.json")),
            &json!({"returncode":rc}),
        )?;
        let diagnostic = fs::read_to_string(stderr)?;
        if rc != expected {
            return Err(format!("{name}: exit {rc}, expected {expected}: {diagnostic}").into());
        }
        let compiler = &docs[&effective]["environment"]["inputs"][index];
        if expected == 2 {
            let location = compiler["location"]
                .as_str()
                .ok_or("missing compiler location")?;
            if !diagnostic.contains(location) || !diagnostic.contains("digest or length changed") {
                return Err(
                    format!("{name}: missing compiler digest diagnostic: {diagnostic}").into(),
                );
            }
        } else {
            let reply: Value = serde_json::from_slice(&fs::read(stdout)?)?;
            if reply["system_aliases"]["proof-link-cc"]
                != json!({
                "alias":compiler["system_alias"],"sha256":compiler["sha256"],"length":compiler["length"]})
            {
                return Err(format!("{name}: registered compiler observation differs").into());
            }
        }
    }
    Ok(())
}
