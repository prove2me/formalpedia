-- Prove2me | Theorems.hex_f2.hex_f7.Thm_GlobalTheory_PolFan_maxMult_lt_of_among_zero
-- name    : GlobalTheory.PolFan.maxMult_lt_of_among_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:45:20.609547+00:00
-- url     : https://prove2.me/theorems/f2f7f967-f0f1-57a5-b3bf-cf6caa418f56
-- title:
--   Pol Fan: max Mult lt of among zero
-- statement:
--   The Pol Fan construction uses the max Mult lt of among zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionLowersMaxCellMultiplicity.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionLowersMaxCellMultiplicity.lean#L16-L33

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_af.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFanStatement
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCellsStatement
import Definitions.hex_f5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] {bar : O → O}

theorem GlobalTheory.PolFan.maxMult_lt_of_among_zero {q M : ℕ} {φ : InvFun O} (hM : 1 ≤ M) (h : maxMult bar q φ ≤ M)
    (h0 : MultCellsAmong bar q φ M 0) : maxMult bar q φ < M := by sorry
