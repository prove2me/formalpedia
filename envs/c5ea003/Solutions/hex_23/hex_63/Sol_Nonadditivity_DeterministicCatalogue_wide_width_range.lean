-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.wide_width_range
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:53.274664+00:00
-- url     : https://prove2.me/submissions/f5f23ca9-0fef-4e7f-acca-aff20687ea39

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Powers of ℓ grow at most as exp((ℓ−336)/2) after normalization
at the endpoint. This avoids estimating the derivative of a logarithm. -/
private theorem monomial {ℓ c : ℝ} (n : ℕ) (degree : (n:ℝ) ≤ 168) (hℓ : 336 ≤ ℓ)
    (base : c*336^n ≤ Real.exp 168) : c*ℓ^n ≤ Real.exp (ℓ/2) := by
  let a := (ℓ-336)/336
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have r : ℓ/336 ≤ Real.exp a := by
    calc
      _ = a+1 := by dsimp [a]; ring
      _ ≤ _ := Real.add_one_le_exp a
  have gr := pow_le_pow_left₀ (by positivity : 0 ≤ ℓ/336) r n
  rw [←Real.exp_nat_mul] at gr
  have growth : (ℓ/336)^n ≤ Real.exp ((ℓ-336)/2) := by
    apply gr.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right degree ha
    dsimp only [a] at h ⊢
    linarith only [h]
  calc
    c*ℓ^n = (c*336^n)*(ℓ/336)^n := by rw [div_pow]; field_simp
    _ ≤ Real.exp 168 * Real.exp ((ℓ-336)/2) :=
      mul_le_mul base growth (pow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

private theorem exp168 : (2.718:ℝ)^168 ≤ Real.exp 168 := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2.718:ℝ))
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 168
  rw [←Real.exp_nat_mul] at h
  simpa only [mul_one,Nat.cast_ofNat] using h



private theorem width_monomial {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    128*Real.log p*(10^6*Real.log p)^8 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  have h := monomial (ℓ:=Real.log p) (c:=128*(10^6:ℝ)^8) 9 (by norm_num) big
    ((by norm_num : 128*(10^6:ℝ)^8*336^9 ≤ 2.718^168).trans exp168)
  convert h using 1; ring





theorem wide_shortfall_pos {p : ℕ} (big : 336 ≤ Real.log (p:ℝ)) : 0 < sharpShortfall p := by
  have logPos : 0 < Real.log (p:ℝ) := by linarith
  have hp := (Real.log_pos_iff (Nat.cast_nonneg p)).mp logPos
  dsimp only [sharpShortfall]
  positivity













end Nonadditivity.DeterministicCatalogue

end

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem solution {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2*sharpHalfWidth p ≤ p^2+1 ∧ (p:ℝ)⁻¹ ≤ sharpShortfall p := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ ℓ := big
  have pos : 0 < ℓ := by linarith
  have scale : 128*ℓ*(10^6*ℓ)^8 ≤ Real.sqrt p := width_monomial hp big
  have rootPos := Real.sqrt_pos.mpr hp
  have length : 128*ℓ/sharpShortfall p ≤ p := by
    rw [sharpShortfall, div_eq_mul_inv, inv_inv]
    change 128*ℓ*(Real.sqrt p * (10^6*ℓ)^8) ≤ p
    calc
      _ = (128*ℓ*(10^6*ℓ)^8)*Real.sqrt p := by ring
      _ ≤ Real.sqrt p*Real.sqrt p := mul_le_mul_of_nonneg_right scale rootPos.le
      _ = p := Real.mul_self_sqrt hp.le
  have p3 : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have even : 2*((p^2+1)/2) = p^2+1 := by obtain ⟨a,ha⟩ := odd.pow (n:=2); omega
  have evR : 2*(((p^2+1)/2:ℕ):ℝ) = (p:ℝ)^2+1 := by exact_mod_cast even
  have slpos := wide_shortfall_pos big
  constructor
  · rw [←even]
    apply Nat.mul_le_mul_left
    apply Nat.ceil_le.mpr
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 128*ℓ/sharpShortfall p) length 2
    change (128*ℓ/sharpShortfall p)^2/2 ≤ _
    linarith only [sq,evR]
  · apply inv_anti₀ (mul_pos rootPos (by positivity))
    have factor := le_mul_of_one_le_left (pow_nonneg (show 0 ≤ 10^6*ℓ by positivity) 8)
      (show 1 ≤ 128*ℓ by linarith only [hl])
    change Real.sqrt p * (10^6*ℓ)^8 ≤ p
    exact (mul_le_mul_of_nonneg_left (factor.trans scale) rootPos.le).trans_eq (Real.mul_self_sqrt hp.le)
