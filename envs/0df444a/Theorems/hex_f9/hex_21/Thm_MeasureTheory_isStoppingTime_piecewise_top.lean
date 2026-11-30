-- Prove2me | Theorems.hex_f9.hex_21.Thm_MeasureTheory_isStoppingTime_piecewise_top
-- name    : MeasureTheory.isStoppingTime_piecewise_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:03:16.054334+00:00
-- url     : https://prove2.me/theorems/f9218271-ab47-447f-bfb7-6240bbcdf34a
-- title:
--   Measure Theory: is Stopping Time piecewise top
-- statement:
--   The source theorem `MeasureTheory.isStoppingTime_piecewise_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L24-L30

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}



variable [Preorder ι] {𝓕 : Filtration ι mΩ}

theorem MeasureTheory.isStoppingTime_piecewise_top [DecidablePred (· ∈ A)]
    (hτ : IsStoppingTime 𝓕 τ) (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsStoppingTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) := by sorry
