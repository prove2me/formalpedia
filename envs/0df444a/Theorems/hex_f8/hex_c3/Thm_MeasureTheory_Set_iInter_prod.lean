-- Prove2me | Theorems.hex_f8.hex_c3.Thm_MeasureTheory_Set_iInter_prod
-- name    : MeasureTheory.Set.iInter_prod
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:15.957171+00:00
-- url     : https://prove2.me/theorems/f8c34b51-df51-4471-90fd-f06822bbca98
-- title:
--   Measure Theory Set: i Inter prod
-- statement:
--   The source theorem `MeasureTheory.Set.iInter_prod` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L77-L81

import Definitions.hex_d9.hex_a4.Def_BrownianMotion_StochasticIntegral_PredictableTime_F001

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

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

theorem MeasureTheory.Set.iInter_prod {α β ι : Type*} {s : Set α} {t : ι → Set β} [hι : Nonempty ι] :
    (⋂ (i : ι), t i) ×ˢ s = ⋂ (i : ι), t i ×ˢ s := by sorry
