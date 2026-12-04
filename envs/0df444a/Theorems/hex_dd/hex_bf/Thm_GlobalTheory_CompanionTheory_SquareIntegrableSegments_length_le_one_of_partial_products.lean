-- Prove2me | Theorems.hex_dd.hex_bf.Thm_GlobalTheory_CompanionTheory_SquareIntegrableSegments_length_le_one_of_partial_products
-- name    : GlobalTheory.CompanionTheory.SquareIntegrableSegments.length_le_one_of_partial_products
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:12:53.716106+00:00
-- url     : https://prove2.me/theorems/ddbf505b-0e7d-54e1-9b0f-96bf2cdb890a
-- title:
--   Square Integrable Segments: length le one of partial products
-- statement:
--   The Square Integrable Segments construction uses the length le one of partial products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L20-L43

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_38.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZeroStatement
import Definitions.hex_19.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterNormEqPowStatement
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocleStatement
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZeroStatement
import Definitions.hex_09.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentLtOfPrecedesStatement
import Definitions.hex_ea.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterExistsStatement
import Definitions.hex_95.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeRevEqProdGe
import Definitions.hex_0a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetAntitoneEnumeration
import Definitions.hex_d6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedAntitoneLastNonpos
import Definitions.hex_32.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableSingleSegment
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareIntegrableSegments

theorem GlobalTheory.CompanionTheory.SquareIntegrableSegments.length_le_one_of_partial_products {h : ℕ} (d e f : Fin h → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd : ∀ i, 0 < d i) (he : Antitone e) (hf : ∀ i, f i = q ^ (d i * e i))
    (hpart : ∀ j : Fin h, j.val + 1 < h → ∏ i ∈ Finset.univ.filter (· ≤ j), f (Fin.rev i) < 1)
    (hfull : ∏ i, f (Fin.rev i) = 1) : h ≤ 1 := by sorry
