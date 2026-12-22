"""Proof dependency checks and worker accounting from CPU N."""
import re

FLAGS = ["-O3", "-std=c++17", "-pthread", "-DTARGET=1", "-DTOWARD=1", "-DGROWTH=1"]


def check_equations(log):
    """Require a proof-dependency report for every new compiler equation."""
    expected = (
        "Geometric.simplePort_eq",
        "Geometric.offset_eq",
        "Geometric.guarded_eq",
        "Geometric.resident_eq",
        "Geometric.boundaryFirst_eq",
        "Geometric.editNeighbour_eq",
        "Geometric.condition_eq",
        "FanRead.screen_eq",
        "FanRead.batchTwo_eq",
        "FanRead.batchThree_eq",
        "FanRead.directly_eq",
        "FanRead.follow_eq",
        "FanRead.handle_eq",
        "StreamCheck.portion_eq",
        "StreamCheck.fromOffer_eq",
        "StreamCheck.one_neighbour",
        "StreamCheck.fromLone_eq",
        "StreamCheck.isolatedHandle_eq",
        "StreamCheck.handle_eq",
        "StreamCheck.accept_eq",
        "StreamCheck.run_eq",
        "StreamCheck.checked_coverage",
        "StreamCheck.checked_job",
        "StreamCheck.checked_closed",
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in expected:
        pattern = r"'Gold\." + re.escape(name) + r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)$"
        reports = re.findall(pattern, log, re.MULTILINE)
        if len(reports) != 1:
            raise ValueError("missing or repeated proof of " + name)
        if reports[0].startswith("depends"):
            axioms = reports[0].split("[", 1)[1][:-1].split(", ")
            if not set(axioms) <= allowed:
                raise ValueError("unexpected proof dependencies for " + name)


def check_build(log):
    check_equations(log)
    claims = ["FanRead.handle_eq"] + ["StreamCheck." + n for n in
        ("handle_eq", "accept_eq", "run_eq", "checked_coverage", "checked_job", "checked_closed")]
    claims += ["Linked." + n for n in
        ("reversed_menu", "pass_eq", "both_eq", "checked_job", "checked_closed",
         "walk_eq", "scheduled", "scheduled_job")]
    for name in ("cursor_unique", "blocks_eq", "arbitrary_cuts"):
        if f"'Gold.Linked.{name}' depends on axioms: [propext, Quot.sound]" not in log:
            raise ValueError("missing proof of block composition")
    for name in ("account_iff", "joins_eq", "every_cut", "accounted", "covered_batch"):
        deps = re.findall(r"'Gold\.Linked\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
        if len(deps) != 1 or not set(deps[0].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError("missing or unexpected task accounting proof for " + name)
    if "sorryAx" in log or "declaration uses 'sorry'" in log or any(
            f"'Gold.{claim}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log
            for claim in claims):
        raise ValueError("unexpected proof dependencies in build.log")
    if "'Gold.Parallel.audit_eq' depends on axioms: [propext, Quot.sound]" not in log:
        raise ValueError("missing proof that the parallel physical audit agrees with the original")


def check_generation(info, limit, length):
    """Reconcile native workers. Lean independently checks all rows and frames."""
    count = info["n"]
    workers = info["workers"]
    if count < 1 or limit < 1 or len(workers) != min(count, limit):
        raise ValueError("wrong producer count")
    width = info["width"]
    if not 1 <= width <= 32 or info["packets"] != (count+width-1)//width:
        raise ValueError("wrong packet count")
    for key in ("n", "bytes", "visits", "packets"):
        if any(w[key] < 0 for w in workers) or sum(w[key] for w in workers) != info[key]:
            raise ValueError(f"producer totals disagree for {key}")
    if length != info["bytes"]+4*count or info["bytes"] < count or info["visits"] < count:
        raise ValueError("incomplete proposal batch")
    for w in workers:
        if (w["n"]+width-1)//width != w["packets"] or w["bytes"] < w["n"] or w["visits"] < w["n"]:
            raise ValueError("inconsistent producer packet")


def worker_report(log, workers, counts, expected):
    lines = log.splitlines()
    if len(lines) != 3 or lines[0] != "static audit passed layers=6 rotations=10":
        raise ValueError("expected one full physical audit and one result")
    setup = re.fullmatch(rf"setup_ns=(\d+) workers={workers}", lines[1])
    linked = "jobs" in counts
    kind = "linked" if linked else "strict"
    pattern = re.escape(expected) + r" ns=(\d+)"
    if linked:
        pattern += r" planning_ns=(\d+)"
    sizes = re.fullmatch(pattern + r" blocks=(\d+) active=(\d+)", lines[2])
    if not setup or not sizes or int(setup[1]) < 1:
        raise ValueError("unexpected Lean response")
    ns, *plan, blocks, active = map(int, sizes.groups())
    n = counts["decisions"]
    # Restarting chunks at a job boundary can add at most one block per boundary.
    least = (n+255)//256
    most = min(n, least + counts.get("jobs", 1) - 1)
    if not least <= blocks <= most or not 1 <= active <= min(workers, blocks):
        raise ValueError("invalid worker totals")
    if ns < 1 or (linked and plan[0] > ns):
        raise ValueError("invalid timing")
    result = dict(ns=ns, blocks=blocks, active=active)
    if linked:
        result["planning_ns"] = plan[0]
    return {"setup_ns": int(setup[1]), kind: result}
