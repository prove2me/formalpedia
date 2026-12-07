-- Prove2me | Theorems.hex_db.hex_ac.Thm_PositivityTheory_Groth_ClsOfF_exh_at
-- name    : PositivityTheory.Groth.ClsOfF.exh_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:55:48.280572+00:00
-- url     : https://prove2.me/theorems/dbac9bb0-8b2c-5c21-b748-dc4b6c7d9462
-- title:
--   Cls Of F: exh at
-- statement:
--   The Cls Of F construction uses the exh at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PeelGood.lean#L96-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PeelGood.lean#L96-L123

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_7b.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfSteps
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_32.hex_9a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_NotAboveTransGenSelf
import Definitions.hex_3c.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
import Definitions.hex_8b.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtPOfFineUniq
import Definitions.hex_39.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentProductEquivalence_CsOrderfree
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_68.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleOfContragredientSocleStatement
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_32.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductHasSocleStatement
import Definitions.hex_a8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsFactorsDualReverseOrderedStatement
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_88.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAllStatement
import Definitions.hex_3b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSegmentDualStatement
import Definitions.hex_bc.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubSegmentProductStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_35.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PeelGood
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos PositivityTheory.Exh GlobalTheory.CompanionTheory.ExhGood
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ClsOfF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Groth.ClsOfF.exh_at (hM : MidP k) (hR : RefineP k) (hS : SwapP k) (hC : CuspEmbP k) (hP : SuppP k) (hJ : JuxtP k)
    (hL : LinkP k) (hm : MinP k) (hG : Zc.PeelGoodP k) (x : IrrGL k) : ∃ 𝔪 : Multiset (Segment k), IsL 𝔪 x.rep := by sorry
