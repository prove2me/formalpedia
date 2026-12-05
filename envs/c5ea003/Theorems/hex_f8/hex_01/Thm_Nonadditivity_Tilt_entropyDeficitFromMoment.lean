-- Prove2me | Theorems.hex_f8.hex_01.Thm_Nonadditivity_Tilt_entropyDeficitFromMoment
-- name    : Nonadditivity.Tilt.entropyDeficitFromMoment
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:27:42.832798+00:00
-- url     : https://prove2.me/theorems/f8017ae2-e300-5612-96a3-efbc397da2c9
-- title:
--   Bounding a radial Weyl moment bounds the mask-averaged entropy deficit
-- statement:
--   Bounding a radial Weyl moment bounds the mask-averaged entropy deficit.
--   The caller supplies the pointwise entropy-versus-purity bound.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Tilt.lean#L125-L149

import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
open Nonadditivity
open Nonadditivity.Tilt

open Finset

theorem Nonadditivity.Tilt.entropyDeficitFromMoment {m : ℕ} {V : Type*} [Fintype V]
    (support : V → Finset (Fin m)) (a : V → ℝ) (f : (Fin m → Bool) → ℝ)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hpos : ∀ b : Fin m → Bool, 0 < ∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x)
    (hdef : ∀ b : Fin m → Bool, f b ≤ Real.log (∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x))
    (hmoment : (∑ x, w ^ (support x).card * a x) ≤ Real.exp R) :
    (∑ b : Fin m → Bool, maskMass v b * f b) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by sorry
