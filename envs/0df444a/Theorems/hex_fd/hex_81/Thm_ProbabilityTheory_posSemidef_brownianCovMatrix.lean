-- Prove2me | Theorems.hex_fd.hex_81.Thm_ProbabilityTheory_posSemidef_brownianCovMatrix
-- name    : ProbabilityTheory.posSemidef_brownianCovMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:05:11.185995+00:00
-- url     : https://prove2.me/theorems/fd811638-60e7-55b2-8765-c227ca4a853e
-- title:
--   Probability Theory: pos Semidef brownian Cov Matrix
-- statement:
--   The source theorem `ProbabilityTheory.posSemidef_brownianCovMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L54-L62

import Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

theorem ProbabilityTheory.posSemidef_brownianCovMatrix (I : Finset ℝ≥0) :
    (brownianCovMatrix I).PosSemidef := by sorry
