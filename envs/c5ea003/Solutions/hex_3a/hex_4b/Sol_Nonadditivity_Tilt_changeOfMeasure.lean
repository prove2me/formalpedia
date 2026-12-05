-- Prove2me | solution 1 for Nonadditivity.Tilt.changeOfMeasure
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:39.098681+00:00
-- url     : https://prove2.me/submissions/52a1ce13-6b36-4cfb-8c1c-3dcc2366f8d4

import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
open Nonadditivity
open Nonadditivity.Tilt

open Finset

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ ν F : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hF : ∀ i, 0 < F i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.log (F i) ≤
      (∑ i, μ i * Real.log (μ i / ν i)) + Real.log (∑ i, ν i * F i) := by
  classical
  let Z := ∑ i, ν i * F i
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => mul_pos (hν i) (hF i)) Finset.univ_nonempty
  have each (i : ι) : μ i * Real.log (F i) ≤
      μ i * Real.log (μ i / ν i) + μ i * Real.log Z + (ν i * F i)/Z - μ i := by
    have hp := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (hν i) (hF i)) (mul_pos (hμ i) hZ))
    rw [Real.log_div (mul_pos (hν i) (hF i)).ne' (mul_pos (hμ i) hZ).ne',
        Real.log_mul (hν i).ne' (hF i).ne', Real.log_mul (hμ i).ne' hZ.ne'] at hp
    have hp' := mul_le_mul_of_nonneg_left hp (hμ i).le
    have cancel : μ i * ((ν i * F i)/(μ i * Z)) = (ν i * F i)/Z := by
      field_simp [(hμ i).ne', hZ.ne']
    simp only [mul_sub, cancel, mul_one] at hp'
    rw [Real.log_div (hμ i).ne' (hν i).ne']
    linarith only [hp']
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, h1, one_mul] at sumle
  change _ ≤ _ + _ + Z / Z - 1 at sumle
  rw [div_self hZ.ne', add_sub_cancel_right] at sumle
  exact sumle
