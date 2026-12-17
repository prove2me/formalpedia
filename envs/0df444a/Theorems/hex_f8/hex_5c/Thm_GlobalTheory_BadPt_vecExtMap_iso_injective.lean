-- Prove2me | Theorems.hex_f8.hex_5c.Thm_GlobalTheory_BadPt_vecExtMap_iso_injective
-- name    : GlobalTheory.BadPt.vecExtMap_iso_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:46:04.852769+00:00
-- url     : https://prove2.me/theorems/f85ca48a-fc04-528e-8711-24dd8ee381e4
-- title:
--   Bad Pt: vec Ext Map iso injective
-- statement:
--   The Bad Pt construction uses the vec Ext Map iso injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L24-L26

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H L : PDivGroup p O}

theorem GlobalTheory.BadPt.vecExtMap_iso_injective (e : G ≅ H) : Function.Injective (vecExtMap e.hom) := by sorry
