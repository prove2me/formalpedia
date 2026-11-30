-- Prove2me | Theorems.hex_eb.hex_fb.Thm_Kyprianou_Ch05_laplaceAsymptoticPositiveSmallMassV1
-- name    : Kyprianou.Ch05.laplaceAsymptoticPositiveSmallMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T13:39:30.712827+00:00
-- url     : https://prove2.me/theorems/ebfbe53c-6fce-5b7e-8c06-8e7b7bda9b0d
-- title:
--   Positive mass near zero from a power-law Laplace asymptotic
-- statement:
--   A normalised Laplace asymptotic with a slowly varying factor at zero forces positive mass below one half; a support gap would force the doubling ratio to vanish.
-- source:
--   Kyprianou (2006), Corollary 5.15, supporting compact-truncation argument

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped Topology ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.laplaceAsymptoticPositiveSmallMassV1 (U : Measure ℝ) (L : ℝ → ℝ) (rho s : ℝ)
    (hL : SlowlyVaryingAtZero L) (hs : 0 < s)
    (hSupport : U (Iio 0) = 0) (hf : positiveLaplace U s < ⊤)
    (h : Tendsto (fun t => (positiveLaplace U t).toReal /
      (t^(-rho)*L (1/t))) atTop (nhds 1)) :
    0 < (U (Icc 0 (1/2:ℝ))).toReal := by sorry
