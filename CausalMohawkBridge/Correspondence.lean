import CausalMohawkBridge.KrumVectors

/-!!
# Lean-side correspondence tests — mirror of the Go test vectors

`internal/multikrum_lean_correspondence_test.go` in Sovereign-Mohawk-Proto
pins, for nine input vectors (six uncapped, three capped), the selection computed by the Lean spec
(`multiKrumSelectImpl` / `multiKrumSelectManyImpl`) and asserts that Go's
`MultiKrumSelect` returns exactly the same indices and gradients. Lean cannot
invoke Go, so the Go half of that check lives in Go.

This module is the *other* half: it re-evaluates the same Lean functions on the
same inputs and asserts they still produce the pinned values, so any drift in
the ported spec is caught by `lake build`. It also exercises the row-12 safety
envelope (`multiKrumSelectSafe`) on and off the boundary.

The vectors and their expected indices live in `KrumVectors.lean`; the drift
gate (`scripts/check_correspondence_vectors.py`) regenerates the same table to
`correspondence_vectors.json` and diffs it against the committed copy, so a
Lean-side change that moves a selection fails CI rather than drifting silently.

The expected values are taken verbatim from the Go test file; the two halves
together are the correspondence claim of row 12. Value agreement is tested; a
*proof* that the Go and Lean implementations agree is not available (Lean
cannot call Go), which is what `NONCLAIMS.md` §6 records.
-/
namespace CausalMohawkBridge.Correspondence

open KrumVectors
open KrumSpec

def check (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  for v in vectors do
    check s!"{v.key}/indices" (multiKrumSelectManyImpl v.nodes (effSelections v) (effNeighbors v) == v.expected)
    if effSelections v = 1 then
      check s!"{v.key}/gradient" (multiKrumSelectImpl v.nodes v.k == expectedGradient v)
  -- row-12 safety envelope
  check "safe_n5_f1" (multiKrumSelectSafe n5f1 1 == some [0.1, 0.1])
  check "safe_n4_f0" (multiKrumSelectSafe n4f0 0 == some [2.0, 3.05])
  check "safe_n4_f1_rejected" (multiKrumSelectSafe n4f0 1 == none)
  check "safe_n3_f0_rejected" (multiKrumSelectSafe n3f0 1 == none)
  -- determinism
  check "deterministic" (multiKrumSelectImpl n7f2 3 == multiKrumSelectImpl n7f2 3)

#eval main

end CausalMohawkBridge.Correspondence