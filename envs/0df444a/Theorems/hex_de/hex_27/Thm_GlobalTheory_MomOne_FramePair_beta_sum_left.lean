-- Prove2me | Theorems.hex_de.hex_27.Thm_GlobalTheory_MomOne_FramePair_beta_sum_left
-- name    : GlobalTheory.MomOne.FramePair.beta_sum_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:36.561792+00:00
-- url     : https://prove2.me/theorems/de278bc4-3978-5c11-b084-314358287345
-- title:
--   Frame Pair: beta sum left
-- statement:
--   The Frame Pair construction uses the beta sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L14-L22

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FramePair
variable {g : ℕ}

theorem GlobalTheory.MomOne.FramePair.beta_sum_left (d : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) {r : ℕ} (c : Fin r → ℂ) (b : Fin r → Fin g → ℂ)
    (w : Fin g → ℂ) : beta d Hm (∑ j, c j • b j) w = ∑ j, c j * beta d Hm (b j) w := by sorry
