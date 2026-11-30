-- Prove2me | Theorems.hex_e5.hex_b0.Thm_ProbabilityTheory_measurePreserving_restrict_gaussianProjectiveFamily
-- name    : ProbabilityTheory.measurePreserving_restrict_gaussianProjectiveFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:59:41.74205+00:00
-- url     : https://prove2.me/theorems/e5b03702-00c4-43c5-ac81-b91c8f1417d7
-- title:
--   Probability Theory: measure Preserving restrict gaussian Projective Family
-- statement:
--   The source theorem `ProbabilityTheory.measurePreserving_restrict_gaussianProjectiveFamily` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L174-L178

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001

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

theorem ProbabilityTheory.measurePreserving_restrict_gaussianProjectiveFamily {I J : Finset ℝ≥0} (hIJ : I ⊆ J) :
    MeasurePreserving (Finset.restrict₂ (π := fun _ ↦ ℝ) hIJ) (gaussianProjectiveFamily J)
      (gaussianProjectiveFamily I) := by sorry
