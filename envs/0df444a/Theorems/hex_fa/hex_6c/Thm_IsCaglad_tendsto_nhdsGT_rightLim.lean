-- Prove2me | Theorems.hex_fa.hex_6c.Thm_IsCaglad_tendsto_nhdsGT_rightLim
-- name    : IsCaglad.tendsto_nhdsGT_rightLim
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:46.189482+00:00
-- url     : https://prove2.me/theorems/fa6c790f-9d4a-44b5-a0fc-1acdabab0ca7
-- title:
--   Is Caglad: tendsto nhds GT right Lim
-- statement:
--   The source theorem `IsCaglad.tendsto_nhdsGT_rightLim` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Cadlag.lean#L160-L162

import Definitions.hex_3c.hex_c8.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Nick Kuhn, Yongxi Lin, Rohit Manokaran, Etienne Marion, Kexing Ying
-/

/-! # Càdlàg functions

This file defines *càdlàg functions*, i.e. right-continuous functions with left limits. These
are for instance a common hypothesis made on stochastic processes.

Using the `to_dual` machinery we also define *càglàd functions* (left-continuous with right limits).

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

to_dual_name_hint Right Left, Cadlag Caglad

variable {X Y : Type*} [TopologicalSpace X] {f g : X → Y}

section Basic

variable [Preorder X] [TopologicalSpace Y]

/- TODO: Cannot tag this with `fun_prop` because it fails when tagging a lemma
because of `to_dual`. -/

end Basic



variable [LinearOrder X] [TopologicalSpace Y]

theorem IsCaglad.tendsto_nhdsGT_rightLim [OrderTopology X] (hf : IsCaglad f) (x : X) :
    Tendsto f (𝓝[>] x) (𝓝 (f.rightLim x)) := by sorry
