# Claude–Lean feedback loop for AshbyProofs

The loop improves through files, not through model weights. Every run reads them first and
leaves them better.

| File | Role |
|---|---|
| `LESSONS.md` | Error → fix pairs. Read before writing any Lean. Append after every fix. |
| `LEMMAS.md` | Index of proved helper lemmas, with what each is for. Reuse before writing new ones. |
| `BACKLOG.md` | Every paper result not yet checked, in dependency order, with its next step. |
| `statements.lock.json` | SHA-256 of every theorem/lemma statement. Frozen statements may not change. |
| `status.json` | Verified status per declaration, written only after the three checks pass. |
| `freeze.py` | `python3 freeze.py check` (report drift) · `freeze.py lock NAME` (freeze one, after Qeis approves). |
| `status.py` | `python3 status.py set NAME checked "<axioms>"` · `status.py render` → `TableA1.md`, `table_s11.tex`. |
| `RUNLOG.md` | One entry per run: item attempted, outcome, time. |

## One iteration

1. Read `LESSONS.md`, `LEMMAS.md`, `BACKLOG.md`; run `python3 freeze.py check`. Stop and report if a
   frozen statement has drifted.
2. Take the first `todo` item in `BACKLOG.md` whose dependencies are `checked`.
3. If the item needs a new statement, write it with `sorry`, mark it `proposed` in `BACKLOG.md`,
   and freeze nothing: Qeis approves new statements. Proving a proposed statement is allowed;
   its status is then `checked (statement pending approval)`.
4. Prove it with the lean-lsp tools: diagnostics after every edit, goals when stuck, Mathlib search
   before writing a helper.
5. Three checks, all required: project builds; no `sorry`/`admit`/`axiom` in AshbyProofs; `#print axioms`
   lists only `propext`, `Classical.choice`, `Quot.sound`.
6. On success: `status.py set`, `status.py render`, update `BACKLOG.md` and `LEMMAS.md`, append to
   `RUNLOG.md`, and `git commit` that one item.
7. On failure after the time budget: leave the file building (comment out or keep `sorry` only in a
   `.dev` file outside the library), record what blocked in `LESSONS.md` and `BACKLOG.md`, append to
   `RUNLOG.md`. Never commit a broken build.

## Git in this folder

The sandboxed shell cannot delete files, so git leaves lock files behind. After every git command,
move any lock this run created directly under `.git` with a new name, for example
`mv .git/HEAD.lock .git/stale-HEAD.lock-$(date +%Y%m%d%H%M%S)` (same for `.git/index.lock` and
`.git/objects/maintenance.lock`). Never move a lock while another git process may be running.

## Rules that do not bend

- Never weaken, reword or delete a frozen statement. Never add an `axiom`. Never edit `statements.lock.json`
  by hand.
- Never mark anything checked without the three checks of this run.
- The paper's Lean tables are generated from `status.json`, never written by hand.
