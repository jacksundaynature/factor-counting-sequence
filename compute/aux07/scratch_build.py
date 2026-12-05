#!/usr/bin/env python3
"""From-scratch build of the FactorCounting modules needed by a target module, into a fresh directory
(does not touch lean/.build). usage: scratch_build.py OUTDIR Module.Name [Module.Name ...]"""
import sys, os, re, subprocess
ROOT='research/factor-counting/lean'
PROJ='open-math-agents/.oma/formal-conjectures'
LP=open('oma-tools/work/LEAN_PATH.txt').read().strip()
out=sys.argv[1]; targets=sys.argv[2:]
order=[]; seen=set()
def rootof(m): return PROJ if m.startswith('OMAStatements') else ROOT
def deps(m):
    path=os.path.join(rootof(m),*m.split('.'))+'.lean'
    return [x for x in re.findall(r'^import\s+(\S+)',open(path).read(),re.M) if x.startswith('FactorCounting') or x.startswith('OMAStatements')]
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in deps(m): visit(d)
    order.append(m)
for t in targets: visit(t)
print("modules:",len(order))
for m in order:
    if os.path.exists(os.path.join(out,*m.split('.'))+'.olean') and '--resume' in os.environ.get('SB',''):
        print(m,'(exists)'); continue
    R=rootof(m); src=os.path.join(R,*m.split('.'))+'.lean'
    ol=os.path.join(out,*m.split('.'))+'.olean'
    os.makedirs(os.path.dirname(ol),exist_ok=True)
    r=subprocess.run(['lean','--root='+R,'-o',ol,src],cwd=PROJ,env=dict(os.environ,LEAN_PATH=out+':'+LP),capture_output=True,text=True)
    out_all=(r.stdout+r.stderr)
    errs=[l for l in out_all.splitlines() if 'error' in l]
    print(m, 'OK' if r.returncode==0 else 'FAIL', flush=True)
    if r.returncode!=0:
        print(out_all[:6000], flush=True)
        if '--keepgoing' not in os.environ.get('SB',''): sys.exit(1)
