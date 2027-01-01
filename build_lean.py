"""Run from a Lean 4.36.0 Mathlib project with lake env python path/to/build_lean.py."""
from pathlib import Path
import argparse, re, subprocess, os, sys

def build(root, output, plan):
    files = {p.stem:p for p in root.glob('Weber*.lean')}
    done, active = set(), set()
    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError('cyclic dependency '+name)
        active.add(name)
        path = files[name]
        source = path.read_text(encoding='utf-8-sig')
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', source):
            raise ValueError('unexpected proof shortcut in '+name)
        for dep in re.findall(r'^public import (Weber\w+)',source,re.M):
            visit(dep)
        active.remove(name)
        print(name,flush=True)
        if not plan:
            out = output/(name+'.olean')
            run = subprocess.run(['lean','-R',str(root),'-o',str(out),str(path)],
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
            print(run.stdout,flush=True)
            run.check_returncode()
            if 'sorryAx' in run.stdout or 'ofReduceBool' in run.stdout:
                raise ValueError('unexpected axiom in '+name)
        done.add(name)
    if not plan:
        version = subprocess.check_output(['lean','--version'],text=True)
        if '4.36.0' not in version:
            sys.exit('Expected Lean 4.36.0, found '+version)
        output.mkdir(exist_ok=True)
        os.environ['LEAN_PATH'] = str(output)+os.pathsep+os.environ.get('LEAN_PATH','')
    for name in sorted(files):
        visit(name)
    print(len(done),'modules', 'scheduled' if plan else 'compiled')

if __name__ == '__main__':
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan',action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    build(root, root/'.lean-build',args.plan)

