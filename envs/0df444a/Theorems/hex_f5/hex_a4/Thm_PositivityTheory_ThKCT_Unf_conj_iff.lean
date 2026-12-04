-- Prove2me | Theorems.hex_f5.hex_a4.Thm_PositivityTheory_ThKCT_Unf_conj_iff
-- name    : PositivityTheory.ThKCT.Unf.conj_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:25.635256+00:00
-- url     : https://prove2.me/theorems/f5a4b061-4559-5060-9ea0-0012f421d862
-- title:
--   Unf: conj iff
-- statement:
--   The Unf construction uses the conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FcCols.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FcCols.lean#L19-L30

import Definitions.hex_ee.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfParH
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT.Fr PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.SW (hypJ)
variable {K : Type} [CommRing K]

theorem PositivityTheory.ThKCT.Unf.conj_iff {n : Type} [Fintype n] [DecidableEq n] (s : K →+* K) {ξ : K} (hξ : IsUnit ξ) {J J' : Matrix n n K} (a : GL n K)
    (ha : ξ • (a.1ᵀ * J * a.1.map s)ᵀ = J') {g h : Matrix n n K} (e : g * a.1 = a.1 * h) :
    (h.map s)ᵀ * J' * h = J' ↔ gᵀ * J * g.map s = J := by sorry
