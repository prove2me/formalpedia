-- Prove2me | solution 1 for Nonadditivity.Tilt.entropyDeficitFromMoment
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:25.621232+00:00
-- url     : https://prove2.me/submissions/c70c4391-e99a-42d1-8064-a4c148f7a45f

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Theorems.hex_3a.hex_4b.Thm_Nonadditivity_Tilt_changeOfMeasure
import Theorems.hex_07.hex_ad.Thm_Nonadditivity_Tilt_maskRelativeEntropy

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
namespace Nonadditivity.Tilt

open Finset





/-- The change from masks to weight moments used in the all-length converse. -/
theorem averagedMaskedScore {m : ℕ} {V : Type*} [Fintype V]
    (w : ℝ) (support : V → Finset (Fin m)) (a : V → ℝ) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (∑ v, (if ∀ i ∈ support v, b i = true then (1:ℝ) else 0) * a v)) =
    ∑ v, w ^ (support v).card * a v := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, supportSurvival]




private theorem mass_pos {m : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (b : Fin m → Bool) : 0 < maskMass q b :=
  Finset.prod_pos (fun i _ => by cases b i <;> simp [hq, sub_pos.mpr hq'])

private theorem mass_sum {m : ℕ} (q : ℝ) : ∑ b : Fin m → Bool, maskMass q b = 1 := by
  simpa [maskMass] using supportSurvival q (∅ : Finset (Fin m))







end Nonadditivity.Tilt

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
open Nonadditivity
open Nonadditivity.Tilt

open Finset

theorem solution {m : ℕ} {V : Type*} [Fintype V]
    (support : V → Finset (Fin m)) (a : V → ℝ) (f : (Fin m → Bool) → ℝ)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hpos : ∀ b : Fin m → Bool, 0 < ∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x)
    (hdef : ∀ b : Fin m → Bool, f b ≤ Real.log (∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x))
    (hmoment : (∑ x, w ^ (support x).card * a x) ≤ Real.exp R) :
    (∑ b : Fin m → Bool, maskMass v b * f b) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let F (b : Fin m → Bool) := ∑ x, (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x
  have bound := changeOfMeasure (maskMass v) (maskMass w) F (mass_pos hv hv')
    (mass_pos hw hw') hpos (mass_sum v)
  rw [maskRelativeEntropy hv hv' hw hw'] at bound
  have heq : (∑ b : Fin m → Bool, maskMass w b * F b) = ∑ x, w ^ (support x).card * a x :=
    averagedMaskedScore w support a
  have hZ : 0 < ∑ b : Fin m → Bool, maskMass w b * F b :=
    Finset.sum_pos (fun b _ => mul_pos (mass_pos hw hw' b) (hpos b)) Finset.univ_nonempty
  have hlog := Real.log_le_log hZ (heq.le.trans hmoment)
  rw [Real.log_exp] at hlog
  exact (Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hdef b) (mass_pos hv hv' b).le)).trans
    (bound.trans (add_le_add_right hlog _))
