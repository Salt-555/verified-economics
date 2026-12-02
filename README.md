# mathlib-lab

Lean 4 workspace for formalized economics. Toolchain pinned in `lean-toolchain`; mathlib in `.lake` (not tracked).

- `Econ/` — formalized results. `docs/ledger.md` is the axiom/hypothesis ledger.
- `scripts/check.sh` — the gate: build, sorry scan, axiom audit. Run it before claiming anything is proved.
- `drafts/` — unchecked scratch, deliberately outside the build.
- `.hermes/plans/` — the current program.

Every command needs `export PATH="$HOME/.elan/bin:$PATH"`.
