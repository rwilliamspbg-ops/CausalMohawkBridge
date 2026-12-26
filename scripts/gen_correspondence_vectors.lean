import CausalMohawkBridge.KrumVectors

open CausalMohawkBridge.KrumVectors

/-- Drift-gate generator: emits `key<TAB>space-separated indices` for every
    pinned vector. Consumed by `scripts/check_correspondence_vectors.py`. -/
def main : IO Unit := do
  for v in vectors do
    let idxs := v.expected.foldl (fun a b => if a.isEmpty then toString b else a ++ " " ++ toString b) ""
    IO.println s!"{v.key}\t{idxs}"