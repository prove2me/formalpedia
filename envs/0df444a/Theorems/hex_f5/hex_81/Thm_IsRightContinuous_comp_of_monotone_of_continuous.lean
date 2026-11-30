-- Prove2me | Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
-- name    : IsRightContinuous.comp_of_monotone_of_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:44.140598+00:00
-- url     : https://prove2.me/theorems/f5810673-4e03-581c-aaf4-0589d541e083
-- title:
--   Is Right Continuous: comp of monotone of continuous
-- statement:
--   The composition of a right-continuous function with a monotone continuous function is
--   right-continuous.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L24-L33

import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

theorem IsRightContinuous.comp_of_monotone_of_continuous {κ : Type*} [LinearOrder ι]
    [PartialOrder κ] [TopologicalSpace κ] [TopologicalSpace E]
    {f : κ → E} (hf : IsRightContinuous f) {ψ : ι → κ} (hψ : Monotone ψ) (hψc : Continuous ψ) :
    IsRightContinuous (f ∘ ψ) := by sorry
