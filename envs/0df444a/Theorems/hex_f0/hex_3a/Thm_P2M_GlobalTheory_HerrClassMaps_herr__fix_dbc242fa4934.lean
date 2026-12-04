-- Prove2me | Theorems.hex_f0.hex_3a.Thm_P2M_GlobalTheory_HerrClassMaps_herr__fix_dbc242fa4934
-- name    : P2M_GlobalTheory_HerrClassMaps_herr__fix_dbc242fa4934
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:32.87042+00:00
-- url     : https://prove2.me/theorems/f03a2938-7ccb-5b8a-92b5-a822b415a5b9
-- title:
--   P2 M Global Theory Herr Class Maps herr  fix dbc242fa4934: P2 M Global Theory Herr Class Maps herr  fix dbc242fa4934
-- statement:
--   The P2 M Global Theory Herr Class Maps herr  fix dbc242fa4934 construction uses the P2 M Global Theory Herr Class Maps herr  fix dbc242fa4934 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L230-L236

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps

theorem P2M_GlobalTheory_HerrClassMaps_herr__fix_dbc242fa4934 {O D ι : Type} [CommRing O] [AddCommGroup D] [Module O D] {γ φ : D →ₗ[O] D}
    {S : Finset ι} {δ : ι → D →ₗ[O] D} {p : D × D} (h : p ∈ herrZ1Δ γ φ S δ) {d : ι} (hd : d ∈ S) :
    δ d p.1 = p.1 ∧ δ d p.2 = p.2 := by sorry

alias «GlobalTheory».«HerrClassMaps».«herrΔ_fix» := P2M_GlobalTheory_HerrClassMaps_herr__fix_dbc242fa4934
