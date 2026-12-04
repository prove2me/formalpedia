-- Prove2me | Theorems.hex_f1.hex_6b.Thm_P2M_GlobalTheory_HwEigen_sqAct_smul__9b01fabb0cbf
-- name    : P2M_GlobalTheory_HwEigen_sqAct_smul__9b01fabb0cbf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:33.986115+00:00
-- url     : https://prove2.me/theorems/f16bcf3f-622c-5eb0-99be-86f061d7890d
-- title:
--   P2 M Global Theory Hw Eigen sq Act smul  9b01fabb0cbf: P2 M Global Theory Hw Eigen sq Act smul  9b01fabb0cbf
-- statement:
--   The P2 M Global Theory Hw Eigen sq Act smul  9b01fabb0cbf construction uses the P2 M Global Theory Hw Eigen sq Act smul  9b01fabb0cbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqUpperEigenvectorWeightEqHighest.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqUpperEigenvectorWeightEqHighest.lean#L43-L46

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqUpperEigenvectorWeightEqHighest
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HwEigen

theorem P2M_GlobalTheory_HwEigen_sqAct_smul__9b01fabb0cbf (K : Type) [Field K] (n : ℕ) (lam : DomWeight n) (B : GL (Fin n) K) (c : K)
    (f : MvPolynomial (Fin n × Fin n) K) : sqAct K n lam B (c • f) = c • sqAct K n lam B f := by sorry

alias «GlobalTheory».«HwEigen».«sqAct_smul'» := P2M_GlobalTheory_HwEigen_sqAct_smul__9b01fabb0cbf
