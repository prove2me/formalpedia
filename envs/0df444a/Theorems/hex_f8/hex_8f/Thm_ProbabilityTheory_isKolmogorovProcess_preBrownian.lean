-- Prove2me | Theorems.hex_f8.hex_8f.Thm_ProbabilityTheory_isKolmogorovProcess_preBrownian
-- name    : ProbabilityTheory.isKolmogorovProcess_preBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:39:46.744705+00:00
-- url     : https://prove2.me/theorems/f88f740a-5fb3-4260-9126-127b20533763
-- title:
--   Kolmogorov bounds for canonical pre-Brownian motion
-- statement:
--   For positive integer $n$, the canonical pre-Brownian process satisfies the Kolmogorov process bound with exponents $2n$ and $n$ and constant $(2n-1)!!$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L394-L423

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

theorem ProbabilityTheory.isKolmogorovProcess_preBrownian {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess preBrownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) := by sorry
