import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped BigOperators

/-- The signed height after the first `j` steps, with `true` denoting an up-step. -/
def CiglerCycle.heightAfter (path : List Bool) (j : ℕ) : ℤ :=
  ((path.take j).map fun up => if up then (1 : ℤ) else -1).sum

/-- Every prefix stays in the strip and the final height is zero. -/
def CiglerCycle.IsStripDyck (m : ℕ) (path : List Bool) : Prop :=
  (∀ j ≤ path.length, 0 ≤ heightAfter path j ∧ heightAfter path j ≤ m) ∧
    heightAfter path path.length = 0

/-- The `q = -1` down-step weights before evaluation at one. -/
noncomputable def CiglerCycle.downWeight (j : ℕ) : Polynomial ℤ :=
  if j % 4 = 0 then 1 else if j % 4 = 1 then Polynomial.X else if j % 4 = 2 then -1
  else -Polynomial.X

/-- Up-steps have weight one. A down-step receives the weight of its arrival height. -/
noncomputable def CiglerCycle.pathWeight (path : List Bool) : Polynomial ℤ :=
  ((List.range path.length).map fun i =>
    if path.getD i true then 1 else downWeight (heightAfter path (i + 1)).toNat).prod

open Classical in
/-- Evaluate the signed sum of paths of semilength `r` at one. -/
noncomputable def CiglerCycle.signedStrip (m r : ℕ) : ℤ :=
  (∑ word : Fin (2 * r) → Bool,
    if IsStripDyck m (List.ofFn word) then pathWeight (List.ofFn word) else 0).eval 1

/-- The adjacency matrix on residues modulo `4 * k`, for positive `k`. -/
def CiglerCycle.adj (k : ℕ) : Matrix (ZMod (4 * k)) (ZMod (4 * k)) ℤ :=
  Matrix.of fun i j => if i + 1 = j ∨ i - 1 = j then 1 else 0

/-- Cigler, arXiv:2608.03363v2, Section 3, Conjecture 1, equation (74). -/
def wishpool_target_prop : Prop :=
  ∀ (k n : ℕ) (hk : 1 ≤ k),
    letI : NeZero (4 * k) := ⟨by omega⟩
    let m := 4 * k - 2
    CiglerCycle.signedStrip m (2 * n + 1) = (CiglerCycle.adj k ^ (2 * n + 1)) 0 1 ∧
      CiglerCycle.signedStrip m (2 * n + 2) = (CiglerCycle.adj k ^ (2 * n + 2)) 0 0 ∧
      (CiglerCycle.adj k ^ (2 * n + 2)) 0 0 = 2 * CiglerCycle.signedStrip m (2 * n + 1)
