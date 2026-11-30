-- Prove2me | Theorems.hex_ec.hex_a3.Thm_GlobalTheory_MomTrans_nnBasis_of_frame
-- name    : GlobalTheory.MomTrans.nnBasis_of_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:08:54.098462+00:00
-- url     : https://prove2.me/theorems/eca32764-fb6d-564d-8121-dde26af28a94
-- title:
--   Mom Trans: nn Basis of frame
-- statement:
--   The Mom Trans construction uses the nn Basis of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslatePrimeToOrderPreservesThetaIntegrality.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslatePrimeToOrderPreservesThetaIntegrality.lean#L21-L58

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegralStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslatePrimeToOrderPreservesThetaIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
noncomputable section
open GlobalTheory GlobalTheory.MomTrans
variable {g : ℕ}

theorem GlobalTheory.MomTrans.nnBasis_of_frame (q : ℕ) (S : Setup g) (hO : S.Ok) (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ)
    (hx : ∀ i, x i ∈ S.La) (hb : ∀ i j, beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0)
    (ha : ∀ i, 0 < a i ∧ Nat.Coprime (a i) q) : S.NNBasis q x := by sorry
