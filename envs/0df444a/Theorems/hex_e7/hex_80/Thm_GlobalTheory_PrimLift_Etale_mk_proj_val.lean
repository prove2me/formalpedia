-- Prove2me | Theorems.hex_e7.hex_80.Thm_GlobalTheory_PrimLift_Etale_mk_proj_val
-- name    : GlobalTheory.PrimLift.Etale.mk_proj_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:06.554889+00:00
-- url     : https://prove2.me/theorems/e780f354-476b-43bd-9506-e40e8f5fd86a
-- title:
--   Etale: mk proj val
-- statement:
--   The Etale construction uses the mk proj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean#L25-L26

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

theorem GlobalTheory.PrimLift.Etale.mk_proj_val {P : Set X → (X → ℂ) → Prop} (e : Etale P) :
    Etale.mk P (Etale.proj P e) e.val = e := by sorry
