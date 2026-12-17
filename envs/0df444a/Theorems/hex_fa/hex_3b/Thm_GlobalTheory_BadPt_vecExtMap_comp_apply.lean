-- Prove2me | Theorems.hex_fa.hex_3b.Thm_GlobalTheory_BadPt_vecExtMap_comp_apply
-- name    : GlobalTheory.BadPt.vecExtMap_comp_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:35:26.038412+00:00
-- url     : https://prove2.me/theorems/fa3bc693-e6bf-51f3-b234-1474ace74d2b
-- title:
--   Bad Pt: vec Ext Map comp apply
-- statement:
--   The Bad Pt construction uses the vec Ext Map comp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L18-L22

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

theorem GlobalTheory.BadPt.vecExtMap_comp_apply (f : G ⟶ H) (g : H ⟶ L) (x : L.VecExt) :
    vecExtMap (f ≫ g) x = vecExtMap f (vecExtMap g x) := by sorry
