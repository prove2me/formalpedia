-- Prove2me | Theorems.hex_e3.hex_34.Thm_GlobalTheory_QLogStep_ql_smul
-- name    : GlobalTheory.QLogStep.ql_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:57:04.843649+00:00
-- url     : https://prove2.me/theorems/e3348f8f-89d4-5924-9958-53ead224569c
-- title:
--   QLog Step: ql smul
-- statement:
--   The QLog Step construction uses the ql smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDivisionStepDecomposition.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDivisionStepDecomposition.lean#L39-L52

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDecompositionOfTangentDivisibleByPStatement
import Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractionsStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDivisionStepDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogStep
variable {O E : Type} [CommRing O] [CommRing E] [Algebra O E] {d : ℕ}

theorem GlobalTheory.QLogStep.ql_smul {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O} (hμ : ∀ i, constantCoeff (μ i) = 0)
    {N : Ideal O} (a : O) {f : MvPowerSeries (Fin d) E} (hf : QL μ N f) :
    QL μ N (algebraMap O E a • f) := by sorry
