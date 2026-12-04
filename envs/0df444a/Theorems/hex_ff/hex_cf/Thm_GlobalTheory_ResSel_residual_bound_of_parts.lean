-- Prove2me | Theorems.hex_ff.hex_cf.Thm_GlobalTheory_ResSel_residual_bound_of_parts
-- name    : GlobalTheory.ResSel.residual_bound_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:53:29.141494+00:00
-- url     : https://prove2.me/theorems/ffcf92ea-01cb-57fd-a804-aa3dfd64e1b9
-- title:
--   Res Sel: residual bound of parts
-- statement:
--   The Res Sel construction uses the residual bound of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerBoundOfAuxiliaryPrimesOdd.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerBoundOfAuxiliaryPrimesOdd.lean#L21-L31

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueCharStatement
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesisStatement
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDualStatement
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityTStatement
import Definitions.hex_f5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalfStatement
import Definitions.hex_43.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobeniusStatement
import Definitions.hex_2e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerDeterminantOrderBoundStatement
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorankStatement
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfComponentsStatement
import Definitions.hex_fa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOdd
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_ResSel_OddBound_residual_bound_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ResSel

theorem GlobalTheory.ResSel.residual_bound_of_parts : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → GreenbergWiles → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), ResidualBoundOddPrimes bkP := by sorry
