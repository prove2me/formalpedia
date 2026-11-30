-- Prove2me | Theorems.hex_e1.hex_7e.Thm_GlobalTheory_UnitLemma_Orbit_prod_integral
-- name    : GlobalTheory.UnitLemma.Orbit.prod_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:15:53.518122+00:00
-- url     : https://prove2.me/theorems/e17e7bf0-a4ac-5891-88e0-24cb23cc996c
-- title:
--   Orbit: prod integral
-- statement:
--   The Orbit construction uses the prod integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaUnitaryGroupOddResidueOfLie.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaUnitaryGroupOddResidueOfLie.lean#L42-L44

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KappaSumZeroAndStableSumMulZeroOfNotIntegralStatement
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultantStatement
import Definitions.hex_ba.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentityStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLocalOddResidueOfLieAlgebraStatement
import Definitions.hex_4d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLie
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_14.Thm_GlobalTheory_UnitLemma_Unr_prod_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ}

theorem GlobalTheory.UnitLemma.Orbit.prod_integral (B₁ B₂ : InvAlg K) (h₁ : IsIntegral K.O B₁.g) (h₂ : IsIntegral K.O B₂.g) :
    IsIntegral K.O (B₁.prod B₂).g := by sorry
