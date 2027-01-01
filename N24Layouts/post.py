"""Additional independent signature check and kernel audit after replay.py."""
import os,sys,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
env=dict(os.environ,PYTHONUTF8="1",ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
math=Path(env.get("MATHLIB",repo/".lake/packages/mathlib")).resolve()
ext=here/"build"
paths=[ext,repo/".lake/n24/build",math/".lake/build/lib/lean",*math.glob(".lake/packages/*/.lake/build/lib/lean"),*(repo/".lake/packages").glob("*/.lake/build/lib/lean")]
env["LEAN_PATH"]=os.pathsep.join(map(str,paths))
subprocess.run(["leanchecker","-v","Global24"],cwd=ext,env=env,check=True)
r=subprocess.check_output(["lean","-j2","AuditGlobal.lean"],cwd=here,env=env,text=True,encoding="utf8")
print(r)
if "Kernel DAG audit passed" not in r or "'Cover24.optimalLayouts24' depends on axioms: [propext, Classical.choice, Quot.sound]" not in r:
    raise SystemExit("Audit failed")

