-- Prove2me | Theorems.hex_eb.hex_8e.Thm_GlobalTheory_TraitLiftGen_isReduced_tensor_of_isIntegralClosure
-- name    : GlobalTheory.TraitLiftGen.isReduced_tensor_of_isIntegralClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:54:44.011755+00:00
-- url     : https://prove2.me/theorems/eb8ebaa1-4596-59d1-901b-1b10815af44c
-- title:
--   Trait Lift Gen: is Reduced tensor of is Integral Closure
-- statement:
--   The Trait Lift Gen construction uses the is Reduced tensor of is Integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L171-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L171-L204

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.TraitLiftGen

theorem GlobalTheory.TraitLiftGen.isReduced_tensor_of_isIntegralClosure (A C O Ω : Type) [CommRing A] [CommRing C] [Algebra A C] [CommRing O]
    [IsDomain O] [Field Ω] [IsAlgClosed Ω] [Algebra A O] [Algebra O Ω] [Algebra A Ω] [IsScalarTower A O Ω]
    [IsIntegralClosure O A Ω] [IsReduced (O ⊗[A] C)] : IsReduced (Ω ⊗[A] C) := by sorry
