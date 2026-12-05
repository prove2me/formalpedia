-- Prove2me | solution 1 for Nonadditivity.NonadditiveForm.singular_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:40.509317+00:00
-- url     : https://prove2.me/submissions/cbdf1184-00a4-48d9-9467-75187932f68e

import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Theorems.hex_6b.hex_0b.Thm_Nonadditivity_ChartCore_even_nullity
import Theorems.hex_19.hex_e7.Thm_Nonadditivity_ChartCore_fixed_vector_probability

open Nonadditivity
open Finset
open scoped Classical

theorem solution {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (even : Even m) (two : (2 : ZMod p) ≠ 0) :
    ((ChartCore.singular (ZMod p) m).card : ℝ) /
      Fintype.card (RandomForm.UpperPairs (Fin m) → ZMod p) ≤ (p : ℝ) / ((p : ℝ)^2 - 1) := by
  classical
  let Form := RandomForm.UpperPairs (Fin m) → ZMod p
  let Word := Fin m → ZMod p
  let C : ℝ := Fintype.card Form
  let R (J : Form) := LinearMap.ker (ChartCore.matrix J).toBilin'
  let rad (J : Form) : Finset Word := univ.filter fun x => x ∈ R J
  let hits (x : Word) : Finset Form := univ.filter fun J => x ∈ R J
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have exchange : (∑ J : Form, ((rad J).card : ℝ)/C) =
      ∑ x : Word, ((hits x).card : ℝ)/C := by
    rw [← sum_div, ← sum_div]
    congr 1
    simp only [rad, hits, Finset.natCast_card_filter]
    exact Finset.sum_comm
  have point (x : Word) : ((hits x).card : ℝ)/C ≤ 1/(p : ℝ)^(m-1) + (if x=0 then 1 else 0) := by
    by_cases hz : x = 0
    · simp [hz, hits, C, hC.ne', Nat.cast_nonneg]
    · rw [if_neg hz, add_zero]
      simpa only [ZMod.card] using ChartCore.fixed_vector_probability x hz
  have upper : (∑ J : Form, ((rad J).card : ℝ)/C) ≤ (p : ℝ) + 1 := by
    rw [exchange]
    apply (sum_le_sum (fun x _ => point x)).trans
    have hpPow : (p : ℝ)^m = (p : ℝ)^(m-1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have one : (∑ x : Word, if x=0 then (1:ℝ) else 0) = 1 := by
      change (∑ x : Fin m → ZMod p, if x=0 then (1:ℝ) else 0) = 1
      simp
    rw [sum_add_distrib, one, sum_const, card_univ, nsmul_eq_mul]
    simp only [Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, hpPow]
    field_simp
    exact le_rfl
  have card_rad (J : Form) : (rad J).card = Fintype.card (R J) := by
    rw [Fintype.card_of_subtype (rad J)]
    simp [rad]
  have lower (J : Form) :
      1 + (if J ∈ ChartCore.singular (ZMod p) m then (p : ℝ)^2 - 1 else 0) ≤
      ((rad J).card : ℝ) := by
    split_ifs with hJ
    · have nz : R J ≠ ⊥ := (mem_filter.mp hJ).2
      have pos : Module.finrank (ZMod p) (R J) ≠ 0 :=
        fun he => nz (Submodule.finrank_eq_zero.mp he)
      have ev := ChartCore.even_nullity (ChartCore.matrix_isAlt J two) two
        (by simpa [Word] using even : Even (Module.finrank (ZMod p) Word))
      change Even (Module.finrank (ZMod p) (R J)) at ev
      obtain ⟨k, eq⟩ := ev
      have rank : 2 ≤ Module.finrank (ZMod p) (R J) := by omega
      rw [card_rad, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      have bound := Nat.pow_le_pow_right (Fact.out : p.Prime).pos rank
      simpa only [add_sub_cancel, Nat.cast_pow] using (Nat.cast_le.mpr bound : ((p^2 : ℕ) : ℝ) ≤ _)
    · rw [card_rad, add_zero]
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (R J))
  have sum_lower := (Finset.sum_le_sum (s := Finset.univ) fun J _ =>
    div_le_div_of_nonneg_right (lower J) hC.le).trans upper
  rw [← sum_div, sum_add_distrib, ← sum_filter] at sum_lower
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter] at sum_lower
  change (C + _)/C ≤ (p : ℝ)+1 at sum_lower
  change _ / C ≤ _
  apply (le_div_iff₀ (by nlinarith : (0 : ℝ) < (p : ℝ)^2 - 1)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hC).2
  linarith only [(div_le_iff₀ hC).mp sum_lower]
