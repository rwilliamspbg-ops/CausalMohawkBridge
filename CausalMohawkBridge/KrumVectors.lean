import CausalMohawkBridge.KrumSpec

/-!!!
# The pinned Multi-Krum correspondence vectors

The input vectors and their expected selections, in one place, so that the
runtime checks (`Correspondence.lean`), the drift-gate generator
(`scripts/gen_correspondence_vectors.lean`) and the checked-in
`correspondence_vectors.json` all read the same table. A new vector is added
here and in exactly one other place (the JSON, via `--write`).

Key names match the upstream `proofs/correspondence_vectors.json` so the two
can be diffed key by key.

The six uncapped vectors pass an explicit neighbour count `k`. The three
capped vectors (`cap_*`) model Go's `MultiKrumSelect(updates, f, m)`, which
uses `k = n - 2f` neighbours and caps the request at `n - f` selections; see
`effSelections`.
-/
namespace CausalMohawkBridge.KrumVectors

open KrumSpec

def nd (id : Nat) (g : List Float) : Node :=
  { id := id, gradient := g, isByzantine := false }

/-- n=5, f=1 → neighbors=2. Three honest gradients clustered near
    `[0.1, 0.1]`, two far Byzantine outliers. -/
def n5f1 : List Node :=
  [nd 0 [0.1, 0.1], nd 1 [0.1, 0.1], nd 2 [0.12, 0.09],
   nd 3 [100.0, -100.0], nd 4 [-99.0, 98.0]]

/-- n=7, f=2 → neighbors=3. Four honest gradients near `[1,1,1]`, three far
    Byzantine outliers. -/
def n7f2 : List Node :=
  [nd 0 [1.0, 1.0, 1.0], nd 1 [1.1, 0.9, 1.0], nd 2 [0.9, 1.1, 1.0],
   nd 3 [1.0, 1.0, 1.1], nd 4 [100.0, -100.0, 0.0],
   nd 5 [-90.0, 90.0, 90.0], nd 6 [0.0, 0.0, -200.0]]

/-- n=4, f=0 → neighbors=2, all honest. -/
def n4f0 : List Node :=
  [nd 0 [2.0, 3.0], nd 1 [2.1, 2.9], nd 2 [1.9, 3.1], nd 3 [2.0, 3.05]]

/-- n=3, f=0 → neighbors=1. Three evenly spaced points give an exact 3-way
    score tie; lowest index must win. -/
def n3f0 : List Node :=
  [nd 0 [0.0], nd 1 [1.0], nd 2 [2.0]]

/-- n=7, f=1 → neighbors=4, m=2. Five honest gradients near `[1,1]`. -/
def n7f1m2 : List Node :=
  [nd 0 [1.0, 1.0], nd 1 [1.05, 0.95], nd 2 [0.95, 1.05], nd 3 [1.02, 0.98],
   nd 4 [0.98, 1.02], nd 5 [50.0, -50.0], nd 6 [-50.0, 50.0]]

/-- n=6, f=1 → neighbors=3, m=3. Four honest gradients near `[2,2,2]`. -/
def n6f1m3 : List Node :=
  [nd 0 [2.0, 2.0, 2.0], nd 1 [2.1, 1.9, 2.0], nd 2 [1.9, 2.1, 2.0],
   nd 3 [2.0, 2.0, 2.1], nd 4 [100.0, -100.0, 0.0], nd 5 [-100.0, 100.0, 0.0]]

/-- Capped vector: n=5, f=1 → k=n-2f=3, m=5 clamped to n-f=4. Four honest
    zero gradients, one far outlier; Go returns the 4 non-outlier indices. -/
def capN5F1M5 : List Node :=
  [nd 0 [0.0], nd 1 [0.0], nd 2 [0.0], nd 3 [0.0], nd 4 [100.0]]

/-- Capped vector: n=7, f=1 → k=n-2f=5, m=9 clamped to n-f=6. Gradients
    `0..6`; the six lowest-scoring selections are returned. -/
def capN7F1M9 : List Node :=
  [nd 0 [0.0], nd 1 [1.0], nd 2 [2.0], nd 3 [3.0], nd 4 [4.0], nd 5 [5.0],
   nd 6 [6.0]]

/-- Capped vector: n=6, f=1 → k=n-2f=4, m=6 clamped to n-f=5. Six identical
    gradients; the tie-break returns the five lowest indices. -/
def capTieN6F1M6 : List Node :=
  [nd 0 [3.0], nd 1 [3.0], nd 2 [3.0], nd 3 [3.0], nd 4 [3.0], nd 5 [3.0]]

/-- One pinned correspondence case. When `f = 0`, `k`/`m` are used directly.
    When `f > 0` the vector is capped: Go's `MultiKrumSelect(updates, f, m)`
    uses `k = n - 2f` neighbours and returns `min m (n - f)` indices. -/
structure KrumVector where
  key : String
  nodes : List Node
  k : Nat
  m : Nat
  expected : List Nat
  f : Nat := 0

/-- Neighbour count actually used: `k` for every vector (capped entries carry
    `k = n - 2f`). -/
def effNeighbors (v : KrumVector) : Nat :=
  v.k

/-- Selections actually requested: `min m (n - f)` for capped vectors, else `m`. -/
def effSelections (v : KrumVector) : Nat :=
  if v.f = 0 then v.m else min v.m (v.nodes.length - v.f)

def vectors : List KrumVector :=
  [ ⟨"multiKrum.n5_f1_m1_honest_cluster", n5f1, 2, 1, [0], 0⟩,
    ⟨"multiKrum.n7_f2_m1_honest_cluster", n7f2, 3, 1, [0], 0⟩,
    ⟨"multiKrum.n4_f0_m1_all_honest", n4f0, 2, 1, [3], 0⟩,
    ⟨"multiKrum.n3_f0_m1_tie_break", n3f0, 1, 1, [0], 0⟩,
    ⟨"multiKrum.n7_f1_m2_honest_cluster", n7f1m2, 4, 2, [0, 3], 0⟩,
    ⟨"multiKrum.n6_f1_m3_honest_cluster", n6f1m3, 3, 3, [0, 3, 1], 0⟩,
    ⟨"multiKrum.cap_n5_f1_m5", capN5F1M5, 3, 5, [0, 1, 2, 3], 1⟩,
    ⟨"multiKrum.cap_n7_f1_m9", capN7F1M9, 5, 9, [2, 3, 4, 1, 5, 0], 1⟩,
    ⟨"multiKrum.cap_tie_n6_f1_m6", capTieN6F1M6, 4, 6, [0, 1, 2, 3, 4], 1⟩ ]

/-- The gradient the `m = 1` selection must return, derived from the pinned
    index (so the input table is the only thing that can drift). -/
def expectedGradient (v : KrumVector) : Option (List Float) :=
  match v.expected with
  | idx :: _ => (getAt? v.nodes idx).map Node.gradient
  | [] => none

end CausalMohawkBridge.KrumVectors