#!/usr/bin/env python3
"""Statement freeze for AshbyProofs and CareProofs. Usage:
  freeze.py check          report frozen statements that changed or vanished (exit 1 on drift)
  freeze.py lock NAME...   freeze the current statement of NAME (only after Qeis approves)
  freeze.py lockall        freeze every current statement (first run only)
  freeze.py list           list declarations and whether they are frozen
"""
import hashlib, json, re, sys, pathlib
ROOT = pathlib.Path(__file__).resolve().parents[2]
LOCK = pathlib.Path(__file__).with_name("statements.lock.json")
DECL = re.compile(r'^(?:theorem|lemma)\s+([\w\'.₀-₉]+)(.*?)(?::=\s*by\b|:=\s*\n)', re.S | re.M)

def statements():
    out = {}
    for f in sorted((ROOT / "AshbyProofs").glob("*.lean")) + sorted((ROOT / "CareProofs").glob("*.lean")):
        text = f.read_text(encoding="utf8")
        ns = re.findall(r'^namespace\s+([\w.]+)', text, re.M)
        prefix = (ns[0] + ".") if ns else ""
        for m in DECL.finditer(text):
            name = prefix + m.group(1)
            body = " ".join(m.group(2).split())
            out[name] = {"file": f.name, "sha256": hashlib.sha256(body.encode()).hexdigest(), "text": body}
    return out

def load():
    return json.loads(LOCK.read_text()) if LOCK.exists() else {}

def save(d):
    LOCK.write_text(json.dumps(d, indent=1, ensure_ascii=False, sort_keys=True) + "\n")

def main(argv):
    cmd = argv[1] if len(argv) > 1 else "check"
    cur, lock = statements(), load()
    if cmd == "check":
        drift = [n for n in lock if n not in cur or cur[n]["sha256"] != lock[n]["sha256"]]
        for n in drift:
            print("DRIFT:", n, "(missing)" if n not in cur else "(statement changed)")
        new = [n for n in cur if n not in lock]
        print(f"{len(lock)} frozen, {len(drift)} drifted, {len(new)} not frozen:", ", ".join(new) or "none")
        return 1 if drift else 0
    if cmd in ("lock", "lockall"):
        names = list(cur) if cmd == "lockall" else argv[2:]
        for n in names:
            if n not in cur:
                print("unknown:", n); return 2
            lock[n] = {k: cur[n][k] for k in ("file", "sha256", "text")}
        save(lock); print("frozen:", ", ".join(names)); return 0
    if cmd == "list":
        for n in cur:
            print(("frozen  " if n in lock else "        ") + n)
        return 0
    print(__doc__); return 2

if __name__ == "__main__":
    sys.exit(main(sys.argv))
