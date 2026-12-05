-- Prove2me | solution 1 for Nonadditivity.CatalogueSubmission.flagged_noise_support_error
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:29:49.242245+00:00
-- url     : https://prove2.me/submissions/11af0ffd-1bb1-400c-8d1e-7f1d0ea0ec7e

import Theorems.hex_70.hex_25.Thm_Nonadditivity_CatalogueSubmission_noise_support_error_exponent
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

open Finset
open scoped Classical
noncomputable section

theorem solution {p m : ℕ} [Fact p.Prime] {F : Type*} [Fintype F] [Nonempty F]
    (l g : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (hg : 0 < g)
    (hW : 0 < Real.logb 2 ((p:ℝ)/Nat.sqrt p)) (rate : g/2 ≤ l*Real.logb 2 ((p:ℝ)/Nat.sqrt p))
    (lists : F → Fin m → Finset (ZMod p)) (sizes : ∀ a i, (lists a i).card = Nat.sqrt p)
    (mass : ((Fin m → Bool) × F) → (Fin m → ZMod p) → ℝ)
    (total : ∀ b a, ∑ z, mass (b,a) z =
        (∏ i, if b i then l else 1-l) * (Fintype.card F : ℝ)⁻¹) :
    let W := Real.logb 2 ((p:ℝ)/Nat.sqrt p)
    let j := ⌊(m:ℝ)*(l*W-g/2)/Real.logb 2 p⌋₊
    let support := fun f : (Fin m → Bool) × F =>
      Fintype.piFinset (fun i => if f.1 i then lists f.2 i else Finset.univ)
    (∑ f, (∑ z, mass f z) * min 1 ((((p^j-1 : ℕ):ℝ) * (support f).card)/(p:ℝ)^m)) ≤
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) := by
  intro W j support
  let count (b : Fin m → Bool) := (Finset.univ.filter (fun i => b i)).card
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have fraction (b : Fin m → Bool) (a : F) :
      ((support (b,a)).card:ℝ)/(p:ℝ)^m = ((Nat.sqrt p:ℝ)/p)^(count b) := by
    dsimp [support]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have denom : (p:ℝ)^m = ∏ _i : Fin m, (p:ℝ) := by simp
    rw [denom, ← Finset.prod_div_distrib]
    calc
      _ = ∏ i, if b i then (Nat.sqrt p:ℝ)/p else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hb : b i = true <;> simp [hb, sizes, hp]
      _ = _ := by rw [← Finset.prod_filter]; simp [count, div_pow]
  have pos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply le_trans _ (Nonadditivity.CatalogueSubmission.noise_support_error_exponent
    (p:=p) (m:=m) l g lo hi hg hW rate)
  apply le_of_eq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have clipped (a : F) :
      (((p^j-1:ℕ):ℝ) * ((support (b,a)).card:ℝ))/(p:ℝ)^m =
      (((p^j-1:ℕ):ℝ) * ((Nat.sqrt p:ℝ)/p)^(count b)) := by
    rw [mul_div_assoc, fraction]
  simp_rw [total, clipped]
  simp [count, j, W, nsmul_eq_mul, pos, mul_assoc, mul_left_comm, mul_comm]
