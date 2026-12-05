-- Prove2me | solution 1 for Nonadditivity.SMRows.prefix_mixture
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:31.483273+00:00
-- url     : https://prove2.me/submissions/0aee58bd-2f9b-4048-9185-640694dc768c

import Definitions.hex_be.hex_c4.Def_CapacityGap_SMMixtureRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The mixture-of-uniforms argument in SM Lemma S21. The mixture is on
prefixes of the words ordered by probability. Its mean log size differs
from the entropy by at most the logarithm of a harmonic sum. -/

noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators

private theorem cross_entropy {X : Type*} [Fintype X] (w r : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hr : ∀ x, 0 < r x) (ht : ∑ x, r x ≤ 1) :
    shannon w ≤ ∑ x, w x * (-Real.log (r x)) := by
  have term (x : X) : -(w x * Real.log (w x)) ≤
      w x * (-Real.log (r x)) + (r x - w x) := by
    rcases (hw x).eq_or_lt with hz | hx
    · simp [← hz, (hr x).le]
    · have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hr x) hx)) hx.le
      simp only [Real.log_div (hr x).ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
      linarith
  have h := sum_le_sum (fun x (_ : x ∈ univ) => term x)
  rw [sum_neg_distrib, sum_add_distrib, sum_sub_distrib, hs] at h
  unfold shannon
  linarith

private theorem telescope (z : ℕ → ℝ) {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i.val ≤ j.val then z j.val - z (j.val+1) else 0) = z i.val - z n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then z j - z (j+1) else 0)]
  rw [← sum_filter]
  have filter : (range n).filter (i.val ≤ ·) = Ico i.val n := by
    ext j
    simp [and_comm]
  rw [filter, sum_Ico_eq_sub _ i.isLt.le, sum_range_sub', sum_range_sub']
  ring

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]









end Nonadditivity.SMRows

end

/-! The mixture-of-uniforms argument in SM Lemma S21. The mixture is on
prefixes of the words ordered by probability. Its mean log size differs
from the entropy by at most the logarithm of a harmonic sum. -/


open Nonadditivity
open Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators





variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem solution (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    ∃ (S : Fin (Fintype.card X) → Finset X) (t : Fin (Fintype.card X) → ℝ),
      (∀ j, (S j).Nonempty) ∧ (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧
      (∀ x, w x = ∑ j, t j * Bell.uniformOn (S j) x) ∧
      shannon w ≤ (∑ j, t j * Real.log (S j).card) +
        Real.log (1 + Real.log (Fintype.card X)) := by
  classical
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  let idx := (Fintype.equivFin X).symm
  let e : Fin n ≃ X := (Tuple.sort (fun i => -w (idx i))).trans idx
  have order : Antitone (w ∘ e) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -w (idx i)) hij
    change -w (e i) ≤ -w (e j) at h
    exact neg_le_neg_iff.mp h
  let S (j : Fin n) := (Iic j).map e.toEmbedding
  have mem (j : Fin n) (x : X) : x ∈ S j ↔ e.symm x ≤ j := by
    simp [S, mem_map_equiv]
  have card (j : Fin n) : (S j).card = j.val+1 := by simp [S, Fin.card_Iic]
  have nonemptyS (j : Fin n) : (S j).Nonempty := card_pos.mp (by rw [card]; omega)
  let z (j : ℕ) := if h : j < n then w (e ⟨j,h⟩) else 0
  let t (j : Fin n) := ((j.val+1 : ℕ) : ℝ) * (z j.val - z (j.val+1))
  have nonneg (j : Fin n) : 0 ≤ t j := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    by_cases h : j.val+1 < n
    · simpa [z,j.isLt,h] using order (show j ≤ (⟨j.val+1,h⟩ : Fin n) from by simp [Fin.le_def])
    · simp [z,j.isLt,h,hw]
  have mix (x : X) : w x = ∑ j, t j * Bell.uniformOn (S j) x := by
    calc
      w x = z (e.symm x).val - z n := by simp [z,(e.symm x).isLt]
      _ = ∑ j : Fin n, if (e.symm x).val ≤ j.val then z j.val - z (j.val+1) else 0 :=
        (telescope z (e.symm x)).symm
      _ = ∑ j, t j * Bell.uniformOn (S j) x := by
        apply sum_congr rfl
        intro j _
        by_cases hi : e.symm x ≤ j
        · simp only [Bell.uniformOn, if_pos ((mem j x).mpr hi), if_pos (Fin.le_def.mp hi), card, t]
          field_simp
        · have hm : x ∉ S j := fun hx => hi ((mem j x).mp hx)
          simp [Bell.uniformOn, hm, show ¬ (e.symm x).val ≤ j.val from hi]
  have total : ∑ j, t j = 1 := calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x := by simp [Bell.uniform_sums_one _ (nonemptyS _)]
    _ = ∑ x, w x := by simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => (mix x).symm
    _ = 1 := hs
  let rank (x : X) : ℝ := ((e.symm x).val+1 : ℕ)
  let C := 1 + Real.log n
  have rankpos (x : X) : 0 < rank x := by dsimp [rank]; positivity
  have cpos : 0 < C := by
    have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    dsimp [C]; linarith
  have harmonic_sum : ∑ x, (rank x)⁻¹ ≤ C := calc
    _ = ∑ j : Fin n, (((j.val+1 : ℕ) : ℝ))⁻¹ := by
      rw [← e.sum_comp (fun x => (rank x)⁻¹)]
      simp [rank]
    _ = (harmonic n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((↑(j+1) : ℝ))⁻¹)]
      simp [harmonic]
    _ ≤ C := harmonic_le_one_add_log n
  have subprob : ∑ x, (rank x)⁻¹ / C ≤ 1 := by
    rw [← sum_div]
    exact (div_le_one cpos).mpr harmonic_sum
  have entropy := cross_entropy w (fun x => (rank x)⁻¹ / C) hw hs
    (fun x => div_pos (inv_pos.mpr (rankpos x)) cpos) subprob
  have overhead : shannon w ≤ (∑ x, w x * Real.log (rank x)) + Real.log C := by
    calc
      _ ≤ ∑ x, w x * (-Real.log ((rank x)⁻¹ / C)) := entropy
      _ = _ := by
        simp_rw [Real.log_div (inv_ne_zero (rankpos _).ne') cpos.ne', Real.log_inv]
        simp [neg_sub, mul_add, sub_neg_eq_add, sum_add_distrib, ← sum_mul, hs, add_comm]
  have within (j : Fin n) (x : X) : Bell.uniformOn (S j) x * Real.log (rank x) ≤
      Bell.uniformOn (S j) x * Real.log (S j).card := by
    by_cases hx : x ∈ S j
    · apply mul_le_mul_of_nonneg_left _ (by simp [Bell.uniformOn,hx])
      apply Real.log_le_log (rankpos x)
      rw [card]
      dsimp [rank]
      exact_mod_cast Nat.succ_le_succ (mem j x |>.mp hx)
    · simp [Bell.uniformOn,hx]
  refine ⟨S,t,nonemptyS,nonneg,total,mix,overhead.trans (add_le_add_left ?_ _)⟩
  calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (rank x) := by
      simp_rw [mix, sum_mul, mul_sum, ← mul_assoc]; rw [sum_comm]
    _ ≤ ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (S j).card :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => within j x)) (nonneg j)
    _ = _ := by
      simp_rw [← sum_mul, Bell.uniform_sums_one _ (nonemptyS _), one_mul]
      rfl
