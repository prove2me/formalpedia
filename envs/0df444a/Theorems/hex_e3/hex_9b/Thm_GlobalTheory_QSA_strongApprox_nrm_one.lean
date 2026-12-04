-- Prove2me | Theorems.hex_e3.hex_9b.Thm_GlobalTheory_QSA_strongApprox_nrm_one
-- name    : GlobalTheory.QSA.strongApprox_nrm_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:35.204132+00:00
-- url     : https://prove2.me/theorems/e39b7163-4656-531e-801e-1ab22f998086
-- title:
--   QSA: strong Approx nrm one
-- statement:
--   The QSA construction uses the strong Approx nrm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationQuaternionNormOneSplit.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationQuaternionNormOneSplit.lean#L33-L45

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_35.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneDivisionQuaternionStatement
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOnePrescribedReAtIdempotentStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebraStatement
import Definitions.hex_ce.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationQuaternionNormOneSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA

theorem GlobalTheory.QSA.strongApprox_nrm_one : ∀ (F : Type) [Field F] [NumberField F] (a b : F), a ≠ 0 → b ≠ 0 → ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε → (S₁.Nonempty ∨ S₂.Nonempty) → (∃ p q : AF F, ε * (algebraMap F (AF F) b - (p ^ 2 - algebraMap F (AF F) a * q ^ 2)) = 0) → ∀ g : DA F a b, nrm g = 1 → g ∈ closure (H0 (a := a) (b := b) ε) := by sorry
