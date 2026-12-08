-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Combinatorics.NarayanaStrip.CiglerCycleWalk

open scoped BigOperators
open D5.S3.Combinatorics.NarayanaStrip.CiglerCycleWalkDefs
open D5.S3.Combinatorics.NarayanaStrip.CiglerCycleWalkTransfer

private theorem ciglerAdj_pow_eq_walkCount (k r : ℕ) (hk : 1 ≤ k)
    [NeZero (4 * k)] (target : ZMod (4 * k)) :
    (CiglerCycle.adj k ^ r) 0 target = (walkCount (4 * k) r target : ℤ) := by
  let next (start : ZMod (4 * k)) (up : Bool) := start + if up then 1 else -1
  have words (word : List Bool) (start : ZMod (4 * k)) :
      wordContribution next (fun _ _ => 1) target start word =
        if start + (word.map fun up => if up then 1 else -1).sum = target
        then 1 else 0 := by
    induction word generalizing start with
    | nil => simp [wordContribution]
    | cons up rest ih =>
      simp only [wordContribution, one_mul, ih, List.map_cons, List.sum_cons]
      simp [next, add_assoc]
  have neighbors_distinct : (-1 : ZMod (4 * k)) ≠ 1 := by
    rw [ne_eq, ZMod.neg_one_eq_one_iff]
    have hFour : 4 ≤ 4 * k := Nat.mul_le_mul_left 4 hk
    omega
  have transfer : (Matrix.of fun start destination =>
      ∑ up : Bool, if next start up = destination then (1 : ℤ) else 0) =
        CiglerCycle.adj k := by
    ext start destination
    simp only [next, Fintype.sum_bool, CiglerCycle.adj, Matrix.of_apply,
      sub_eq_add_neg, Bool.false_eq_true, ite_true, ite_false]
    by_cases plus : start + 1 = destination
    · have minus : start + -1 ≠ destination := by
        intro eq
        exact neighbors_distinct (add_left_cancel (eq.trans plus.symm))
      simp [plus, minus]
    · by_cases minus : start + -1 = destination <;> simp [plus, minus]
  rw [← transfer, ← weighted_walks_eq_pow next (fun _ _ => 1) r 0 target]
  simp_rw [words]
  simp only [List.map_ofFn, List.sum_ofFn, zero_add]
  exact (Finset.natCast_card_filter _ _).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk
  let : NeZero (4 * k) := ⟨by omega⟩
  change CiglerCycle.signedStrip (4 * k - 2) (2 * n + 1) =
        (CiglerCycle.adj k ^ (2 * n + 1)) 0 1 ∧
      CiglerCycle.signedStrip (4 * k - 2) (2 * n + 2) =
        (CiglerCycle.adj k ^ (2 * n + 2)) 0 0 ∧
      (CiglerCycle.adj k ^ (2 * n + 2)) 0 0 =
        2 * CiglerCycle.signedStrip (4 * k - 2) (2 * n + 1)
  rw [ciglerAdj_pow_eq_walkCount k (2 * n + 1) hk 1,
    ciglerAdj_pow_eq_walkCount k (2 * n + 2) hk 0]
  exact D5.S3.Combinatorics.NarayanaStrip.CiglerCycleWalk.result k n hk
