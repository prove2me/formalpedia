-- Prove2me | Theorems.hex_e4.hex_4e.Thm_GlobalTheory_MixCompare_invT_conj_blkGL
-- name    : GlobalTheory.MixCompare.invT_conj_blkGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:21:14.431152+00:00
-- url     : https://prove2.me/theorems/e44e1d3c-2ea2-5c93-b55b-22c8adc0175a
-- title:
--   Mix Compare: inv T conj blk GL
-- statement:
--   The Mix Compare construction uses the inv T conj blk GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleRealizationSquareClass.lean#L412-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleRealizationSquareClass.lean#L412-L418

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_e4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlipAtEq
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_19.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSuppSplit
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticSelfZeroSplitSupported
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityTensorModelVWStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhatStatement
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorSymplecticFormAtSplitFinitePlaceStatement
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_a3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceIsoReadingComponentsCharactersStatement
import Definitions.hex_c4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChangeStatement
import Definitions.hex_56.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleRealizationSquareClass
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram blkU conjU UB)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple UAt ratU mat Acts SInf At piW psiLoc)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.MixCompare
open GlobalTheory.FlipMatch
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (blk_mul blk_one blk_map blk_transpose)

theorem GlobalTheory.MixCompare.invT_conj_blkGL {K : Type} [Field K] {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (c : GL (Fin d) K) (C₁ K₁ : GL (Fin p) K)
    (C₂ K₂ : GL (Fin q) K) : invT (c⁻¹ * blkGL e (C₁ * invT K₁ * C₁⁻¹, C₂ * invT K₂ * C₂⁻¹) * c) =
      invT (c⁻¹ * blkGL e (C₁, C₂)) * blkGL e (K₁, K₂) * (invT (c⁻¹ * blkGL e (C₁, C₂)))⁻¹ := by sorry
