"""Build the isolated n=23 closure under lake env, then replay and audit it."""
import concurrent.futures as futures
import graphlib
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
os.chdir(root)
src = root / "N23"
out = root / ".lake/n23"
out.mkdir(exist_ok=True)
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
spec = root / ".lake/build/lib/lean/DiskCovering/Spec.olean"
deps = {}
for path in src.glob("*.lean"):
    source = path.read_text()
    if re.search(r"\b(native_decide|sorry|admit)\b|^axiom ", source, re.M):
        raise ValueError(path)
    deps[path.stem] = {m for m in re.findall(r"^import (\S+)", source, re.M)
                       if m.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init"}
                       and m != "DiskCovering.Spec"}


def build(name):
    target = out / (name + ".olean")
    inputs = [src / (name + ".lean"), *(out / (m + ".olean") for m in deps[name])]
    if name == "Statement":
        inputs.append(spec)
    if name not in {"Optimal23", "Statement"} and target.exists() and all(
            p.stat().st_mtime_ns < target.stat().st_mtime_ns for p in inputs):
        return name
    print("Building", name, flush=True)
    tmp = target.with_suffix(".tmp.olean")
    subprocess.run(["lean", "-j1", "-R", src, "-o", tmp, inputs[0]], check=True)
    tmp.replace(target)
    return name


graph = graphlib.TopologicalSorter(deps)
graph.prepare()
pending = set()
with futures.ThreadPoolExecutor(int(os.getenv("JOBS", "2"))) as pool:
    while graph.is_active():
        pending.update(pool.submit(build, n) for n in graph.get_ready())
        done, pending = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
        for job in done:
            graph.done(job.result())

for name in ("Optimal23", "Statement"):
    subprocess.run(["leanchecker", "-v", name], check=True)
audit = "audits/N23.lean"
reports = subprocess.check_output(["lean", audit])
subprocess.run(["awk", "-v", "main=DiskCovering.N23.global", "-v", "total=13",
                "-f", "scripts/check-axioms.awk", audit, "-"], input=reports, check=True)
