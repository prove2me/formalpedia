-- Prove2me | Theorems.hex_fb.hex_ca.Thm_P2M_GlobalTheory_LogDR__Multi_coord_ne_zero_853a72c2a0c9
-- name    : P2M_GlobalTheory_LogDR__Multi_coord_ne_zero_853a72c2a0c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:14:45.725249+00:00
-- url     : https://prove2.me/theorems/fbcafc66-4c70-572d-8604-9386e37a8d98
-- title:
--   P2 M Global Theory Log DR  Multi coord ne zero 853a72c2a0c9: P2 M Global Theory Log DR  Multi coord ne zero 853a72c2a0c9
-- statement:
--   The P2 M Global Theory Log DR  Multi coord ne zero 853a72c2a0c9 construction uses the P2 M Global Theory Log DR  Multi coord ne zero 853a72c2a0c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/TopLogFormsCanonicalGenerator.lean#L237-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/TopLogFormsCanonicalGenerator.lean#L237-L256

import Mathlib
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
import Definitions.hex_65.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsEqChartForms
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTop
import Definitions.hex_ed.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_TopLogFormsCanonicalGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.LogDR GlobalTheory.LogPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open TopForm GlobalTheory.Cartier.CartierDiv

theorem P2M_GlobalTheory_LogDR__Multi_coord_ne_zero_853a72c2a0c9 {K : Type} [Field K] {n : ℕ} (x : Fin n → Kˣ) (hx : IsCoord x) :
    ExteriorAlgebra.ιMulti K n (fun j => dK (x j : K)) ≠ 0 := by sorry

alias «GlobalTheory».«LogDR».«ιMulti_coord_ne_zero» := P2M_GlobalTheory_LogDR__Multi_coord_ne_zero_853a72c2a0c9
