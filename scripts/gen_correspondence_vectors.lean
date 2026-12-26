import CausalMohawkBridge.CorrespondencePins

open CausalMohawkBridge.CorrespondencePins

/-- Drift-gate generator: emits `key<TAB>value` for every pin (nine Multi-Krum
    vectors recomputed from the spec, plus the Chernoff and Lorentz cases
    transcribed from upstream's Go test). Consumed by
    `scripts/check_correspondence_vectors.py`. -/
def main : IO Unit := do
  for (k, v) in pins do IO.println s!"{k}\t{v}"
