-- Prove2me | solution 1 for Nonadditivity.Tilt.maskRelativeEntropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:58.744134+00:00
-- url     : https://prove2.me/submissions/ba0cf1f7-eba5-42f2-a9e6-7029b3243728

import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
namespace Nonadditivity.Tilt

open Finset












private theorem mass_sum {m : ℕ} (q : ℝ) : ∑ b : Fin m → Bool, maskMass q b = 1 := by
  simpa [maskMass] using supportSurvival q (∅ : Finset (Fin m))

private theorem mass_at {m : ℕ} (q : ℝ) (i : Fin m) :
    (∑ b : Fin m → Bool, maskMass q b * (if b i then (1:ℝ) else 0)) = q := by
  simpa [maskMass] using supportSurvival q ({i} : Finset (Fin m))





end Nonadditivity.Tilt

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
open Nonadditivity
open Nonadditivity.Tilt

open Finset

theorem solution {m : ℕ} {v w : ℝ} (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) :
    (∑ b : Fin m → Bool, maskMass v b * Real.log (maskMass v b / maskMass w b)) =
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) := by
  let a := Real.log (v/w)
  let c := Real.log ((1-v)/(1-w))
  have split (b : Fin m → Bool) : Real.log (maskMass v b / maskMass w b) =
      ∑ i, ((if b i then (1:ℝ) else 0) * (a-c) + c) := by
    unfold maskMass
    rw [← Finset.prod_div_distrib, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i _
      cases b i <;> simp [a, c]
    · intro i _
      cases b i <;> simp [hv.ne', hw.ne', (sub_pos.mpr hv').ne', (sub_pos.mpr hw').ne']
  simp_rw [split, Finset.mul_sum]
  rw [Finset.sum_comm]
  have fixed (i : Fin m) :
      (∑ b : Fin m → Bool, maskMass v b * ((if b i then (1:ℝ) else 0) * (a-c) + c)) =
        v * a + (1-v) * c := by
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass_at, mass_sum]
    ring
  simp_rw [fixed]
  simp [a, c, mul_add]
