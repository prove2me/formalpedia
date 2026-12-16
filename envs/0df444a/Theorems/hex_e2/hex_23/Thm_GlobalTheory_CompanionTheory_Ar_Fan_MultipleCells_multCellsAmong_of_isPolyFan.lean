-- Prove2me | Theorems.hex_e2.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Fan_MultipleCells_multCellsAmong_of_isPolyFan
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells.multCellsAmong_of_isPolyFan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:08:51.74847+00:00
-- url     : https://prove2.me/theorems/e223bd26-53bc-5a5a-9718-b9389bd5b215
-- title:
--   Multiple Cells: mult Cells Among of is Poly Fan
-- statement:
--   The Multiple Cells construction uses the mult Cells Among of is Poly Fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MultipleCellsAmongPolyhedralFan.lean#L48-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MultipleCellsAmongPolyhedralFan.lean#L48-L85

import Mathlib
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_a3.hex_78.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MultipleCellsAmongPolyhedralFan
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_PolFan_CellClass_multCellsAmong_of_isPolyFan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.PolFan.CellClass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells

theorem GlobalTheory.CompanionTheory.Ar.Fan.MultipleCells.multCellsAmong_of_isPolyFan : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O]
    (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (φ : InvFun O),
    IsPolyFan bar q φ → ∀ M : ℕ, ∃ n : ℕ, MultCellsAmong bar q φ M n := by sorry
