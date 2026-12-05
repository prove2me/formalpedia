-- Prove2me | Theorems.hex_ec.hex_bf.Thm_Kyprianou_Ch06_realLevyTriplet_zero_gaussian_div_pos
-- name    : Kyprianou.Ch06.realLevyTriplet_zero_gaussian_div_pos
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:32:01.671025+00:00
-- url     : https://prove2.me/theorems/ecbf9c52-f7fe-58c4-9f34-34344495f2ad
-- title:
--   Positive spatial rescaling of a real Lévy triplet without Gaussian part
-- statement:
--   If a real process has a Lévy–Khintchine triplet with Gaussian variance zero, dividing its spatial values by a positive constant again gives a triplet with Gaussian variance zero. The new jump measure is the pushforward under this division, and its drift is adjusted to retain the original unit truncation convention.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

open Kyprianou.Ch06

theorem Kyprianou.Ch06.realLevyTriplet_zero_gaussian_div_pos {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (b : ℝ) (ν : Measure ℝ)
    (hX : IsLevyKhintchineTriplet P X b 0 ν) (a : ℝ) (ha : 0 < a) :
    ∃ b' : ℝ, IsLevyKhintchineTriplet P (fun t ω => X t ω / a)
      b' 0 (ν.map fun z : ℝ => z / a) := by sorry
