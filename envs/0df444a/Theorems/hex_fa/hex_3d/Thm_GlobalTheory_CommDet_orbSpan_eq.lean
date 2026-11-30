-- Prove2me | Theorems.hex_fa.hex_3d.Thm_GlobalTheory_CommDet_orbSpan_eq
-- name    : GlobalTheory.CommDet.orbSpan_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:12.565376+00:00
-- url     : https://prove2.me/theorems/fa3d8864-ea3e-479c-b1c4-9c9bde011e37
-- title:
--   Comm Det: orb Span eq
-- statement:
--   The Comm Det construction uses the orb Span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L166-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L166-L191

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}

theorem GlobalTheory.CommDet.orbSpan_eq {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    (hS : Stab C U) (hC : Comm C U) (hI : Irr C U) {Y : Submodule ℂ V}
    (hYU : Y ≤ U) (hYS : Stab (drop C v) Y) (hY : Y ≠ ⊥) : orbSpan C v Y = U := by sorry
