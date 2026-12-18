#!/usr/bin/env python3
"""Verified status of paper results. Usage:
  status.py set NAME STATUS "AXIOMS"   STATUS: checked | checked-pending-approval | stated | not-started
  status.py render                      writes TableA1.md (chapter) and table_s11.tex (companion)
  status.py show
Only call `set ... checked` after this run's three checks passed.
"""
import json, sys, datetime, pathlib
HERE = pathlib.Path(__file__).parent
DB = HERE / "status.json"
STD = {"propext", "Classical.choice", "Quot.sound"}

def load(): return json.loads(DB.read_text()) if DB.exists() else {}
def save(d): DB.write_text(json.dumps(d, indent=1, ensure_ascii=False) + "\n")

def main(a):
    d = load()
    if len(a) > 1 and a[1] == "set":
        name, status, axioms = a[2], a[3], a[4] if len(a) > 4 else ""
        ax = {x.strip() for x in axioms.replace("[", "").replace("]", "").split(",") if x.strip()}
        if status.startswith("checked") and not ax <= STD:
            print("REFUSED: non-standard axioms", ax - STD); return 1
        e = d.get(name, {})
        e.update(status=status, axioms=sorted(ax), date=datetime.date.today().isoformat())
        d[name] = e; save(d); print("set", name, status); return 0
    if len(a) > 1 and a[1] == "render":
        rows = [v | {"name": k} for k, v in d.items() if v.get("chapter")]
        md = ["| Lean name | Chapter | Companion (3rd ed.) | Status |", "|---|---|---|---|"]
        tex = []
        for r in rows:
            st = {"checked": "Checked", "checked-pending-approval": "Checked (statement pending approval)",
                  "stated": "Stated, not proved", "not-started": "Not started"}.get(r["status"], r["status"])
            esc = lambda c: str(c).replace("|", "\\|")
            md.append(f"| {esc(r['lean'])} | {esc(r['chapter'])} | {esc(r['companion'])} | {st} |")
            tex.append(f"{r['companion']} & \\texttt{{{r['lean'].replace('_', chr(92)+'_')}}} & {st} \\\\")
        (HERE / "TableA1.md").write_text("\n".join(md) + "\n")
        (HERE / "table_s11.tex").write_text("\n".join(tex) + "\n")
        print(f"rendered {len(rows)} rows"); return 0
    for k, v in d.items(): print(v.get("status"), k)
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv))
