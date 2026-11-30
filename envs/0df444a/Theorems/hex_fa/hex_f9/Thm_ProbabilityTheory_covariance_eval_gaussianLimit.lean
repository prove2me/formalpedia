-- Prove2me | Theorems.hex_fa.hex_f9.Thm_ProbabilityTheory_covariance_eval_gaussianLimit
-- name    : ProbabilityTheory.covariance_eval_gaussianLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:12.339174+00:00
-- url     : https://prove2.me/theorems/faf981b3-65b9-5163-97fa-78fbec1aefe4
-- title:
--   Probability Theory: covariance eval gaussian Limit
-- statement:
--   The source theorem `ProbabilityTheory.covariance_eval_gaussianLimit` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L207-L214

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

variable [DecidableEq ι]

theorem ProbabilityTheory.covariance_eval_gaussianLimit {s t : ℝ≥0} :
    cov[fun x ↦ x s, fun x ↦ x t; gaussianLimit] = min s t := by sorry
