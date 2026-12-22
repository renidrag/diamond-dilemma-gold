"""Build the complete Lean project in a new directory and replay its declarations."""
import os
import re
import shutil
import subprocess
import sys

import engine
from records import ROOT, require
from storage import digest, fresh, move_new, private_dir, read_json, save

TOOLS = ("checker", "producer", "schedule", "archive")
REPORTS = ("Linked.matched", "Linked.transfer", "Linked.checked_transfer",
           "Linked.closed_ledger", "Linked.transfer_batches", "Linked.closed_batches",
           "Campaign.rotate", "Campaign.count", "Campaign.distinct", "Campaign.no_answer")


def validate(log):
    engine.check_build(log)
    for n in REPORTS:
        matches = re.findall(r"'Gold\."+re.escape(n)+r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)$", log, re.M)
        require(len(matches) == 1, f"missing or repeated proof of {n}")
        if matches[0].startswith("depends"):
            deps = set(matches[0].split("[", 1)[1][:-1].split(", "))
            require(deps <= {"propext", "Classical.choice", "Quot.sound"}, f"unexpected axiom for {n}")


def environment(workers):
    # Respect the selected compiler and installed toolchain. Ignore any
    # enclosing Lean workspace, binary cache or search path.
    env = {k:v for k,v in os.environ.items() if k in
           ("HOME", "PATH", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME", "SDKROOT")}
    return dict(env, LEAN_NUM_THREADS=str(workers))


def build(work, release, workers, lock):
    require(sys.byteorder == "little", "a little-endian machine is required")
    stage = fresh(work, "building")
    src = stage / "src"
    shutil.copytree(ROOT / "src", src)
    env = environment(min(4, workers))
    flags = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror"]
    cmds = [
        ["c++", *engine.FLAGS, "producer.cpp", "-o", "../producer"],
        ["c++", *flags, "schedule.cpp", "-o", "../schedule"],
        ["c++", *flags, "archive.cpp", "-o", "../archive"],
        ["lake", "build", "campaign"],
        ["lake", "env", "leanchecker", "--fresh", "Main"],
    ]
    print("Building the CPU verifier and checking the Lean declarations", flush=True)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=src,
                                      env=env, timeout=120, text=True)
    require(version.startswith("Lean (version 4.34.1,"), "install the exact Lean 4.34.1 toolchain")
    log = stage / "build.log"
    with log.open("x") as out:
        for cmd in cmds:
            print("Running", *cmd, file=out, flush=True)
            subprocess.run(cmd, cwd=src, stdout=out, stderr=subprocess.STDOUT, env=env,
                           pass_fds=(lock,), check=True, timeout=1800)
        out.flush()
        os.fsync(out.fileno())
    validate(log.read_text())
    shutil.copyfile(src / ".lake/build/bin/campaign", stage / "checker")
    (stage / "checker").chmod(0o700)
    compiler = subprocess.check_output(["c++", "--version"], text=True, env=env).splitlines()[0]
    files = {name:digest(stage/name) for name in (*TOOLS, "build.log")}
    output = dict(release=release, lean=version.strip(), compiler=compiler, files=files)
    save(stage / "build.json", output)
    move_new(stage, work / "build")
    return output


def verify(work, release):
    folder = work / "build"
    private_dir(folder)
    record = read_json(folder / "build.json")
    require(record["release"] == release, "this workspace belongs to another source release")
    require(set(record["files"]) == set(TOOLS) | {"build.log"}, "missing build record")
    for name, pin in record["files"].items():
        require(digest(folder/name) == pin, f"changed build artifact: {name}")
    validate((folder/"build.log").read_text())
    return record
