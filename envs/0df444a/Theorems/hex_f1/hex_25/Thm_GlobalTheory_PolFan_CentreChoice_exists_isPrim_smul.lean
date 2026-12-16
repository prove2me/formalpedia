-- Prove2me | Theorems.hex_f1.hex_25.Thm_GlobalTheory_PolFan_CentreChoice_exists_isPrim_smul
-- name    : GlobalTheory.PolFan.CentreChoice.exists_isPrim_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:12.055903+00:00
-- url     : https://prove2.me/theorems/f125b9a6-bc3f-5f6d-9828-0569cf8653b9
-- title:
--   Centre Choice: exists is Prim smul
-- statement:
--   The Centre Choice construction uses the exists is Prim smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimitiveBalancedFormFracCoordsOfCellMult.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimitiveBalancedFormFracCoordsOfCellMult.lean#L12-L39

import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_f1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.CentreChoice
variable {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X]

theorem GlobalTheory.PolFan.CentreChoice.exists_isPrim_smul {x : balForms bar X} (hx : x ≠ 0) :
    ∃ (g : ℕ) (v : balForms bar X), 0 < g ∧ x = g • v ∧ IsPrim bar v := by sorry
