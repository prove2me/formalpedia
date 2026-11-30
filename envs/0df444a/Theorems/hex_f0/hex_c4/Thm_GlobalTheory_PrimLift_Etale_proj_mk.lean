-- Prove2me | Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
-- name    : GlobalTheory.PrimLift.Etale.proj_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:38.061898+00:00
-- url     : https://prove2.me/theorems/f0c4a232-0b72-4c67-afa6-0bf95eef0dcd
-- title:
--   Etale: proj mk
-- statement:
--   The Etale construction uses the proj mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L19-L20

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PrimLift.Etale.proj_mk (P : Set X → (X → ℂ) → Prop) (y : X) (c : ℂ) :
    Etale.proj P (Etale.mk P y c) = y := by sorry

attribute [defeq] GlobalTheory.PrimLift.Etale.proj_mk
