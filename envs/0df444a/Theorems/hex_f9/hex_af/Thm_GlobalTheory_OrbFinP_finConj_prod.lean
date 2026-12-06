-- Prove2me | Theorems.hex_f9.hex_af.Thm_GlobalTheory_OrbFinP_finConj_prod
-- name    : GlobalTheory.OrbFinP.finConj_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:06.553558+00:00
-- url     : https://prove2.me/theorems/f9afca42-a9b5-5883-a201-cce18a791556
-- title:
--   Orb Fin P: fin Conj prod
-- statement:
--   The Orb Fin P construction uses the fin Conj prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L23-L35

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP

theorem GlobalTheory.OrbFinP.finConj_prod {H₁ H₂ : Type} [Group H₁] [Group H₂] (U₁ : Subgroup H₁) (U₂ : Subgroup H₂) (a₁ : H₁)
    (a₂ : H₂) (h₁ : FinConj U₁ a₁) (h₂ : FinConj U₂ a₂) : FinConj (U₁.prod U₂) (a₁, a₂) := by sorry
