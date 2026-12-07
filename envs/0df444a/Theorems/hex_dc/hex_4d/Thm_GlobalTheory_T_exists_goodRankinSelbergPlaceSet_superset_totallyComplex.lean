-- Prove2me | Theorems.hex_dc.hex_4d.Thm_GlobalTheory_T_exists_goodRankinSelbergPlaceSet_superset_totallyComplex
-- name    : GlobalTheory.T.exists_goodRankinSelbergPlaceSet_superset_totallyComplex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:54.625804+00:00
-- url     : https://prove2.me/theorems/dc4d8b0b-b438-5820-b6f3-2e6f8d89fa4c
-- title:
--   T: exists good Rankin Selberg Place Set superset totally Complex
-- statement:
--   The T construction uses the exists good Rankin Selberg Place Set superset totally Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCoStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRankinSelbergPlaceSetSupersetTotallyCoStatement.lean#L6-L7

import Mathlib
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCo
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_2d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_goodRankinSelbergPlaceSet_superset_totallyComplex : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (T : Finset (HeightOneSpectrum (𝓞 E))), ∃ T' : Finset (HeightOneSpectrum (𝓞 E)), T ⊆ T' ∧ IsGood T' := by sorry
