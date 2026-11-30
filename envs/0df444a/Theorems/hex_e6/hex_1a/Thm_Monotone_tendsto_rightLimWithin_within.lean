-- Prove2me | Theorems.hex_e6.hex_1a.Thm_Monotone_tendsto_rightLimWithin_within
-- name    : Monotone.tendsto_rightLimWithin_within
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:02.077787+00:00
-- url     : https://prove2.me/theorems/e61a2ad9-843b-4fec-9429-3143dbd576de
-- title:
--   Monotone: tendsto right Lim Within within
-- statement:
--   The source theorem `Monotone.tendsto_rightLimWithin_within` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L497-L499

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

theorem Monotone.tendsto_rightLimWithin_within (x : α) :
    Tendsto f (𝓝[Ioi x ∩ s] x) (𝓝[≥] rightLimWithin f s x) := by sorry
