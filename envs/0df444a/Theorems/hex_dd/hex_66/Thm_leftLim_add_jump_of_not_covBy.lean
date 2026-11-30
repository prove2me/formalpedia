-- Prove2me | Theorems.hex_dd.hex_66.Thm_leftLim_add_jump_of_not_covBy
-- name    : leftLim_add_jump_of_not_covBy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:05.770768+00:00
-- url     : https://prove2.me/theorems/dd66362f-5547-4ea4-8169-5ca6a372bafe
-- title:
--   left Lim add jump of not cov By
-- statement:
--   The source theorem `leftLim_add_jump_of_not_covBy` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L54-L57

import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

theorem leftLim_add_jump_of_not_covBy {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : ∀ s, ¬ s ⋖ t) :
    leftLim f t + Δ f t = f t := by sorry
