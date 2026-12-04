-- Prove2me | Theorems.hex_e9.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_sign_mul_a3fa39118595
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_sign_mul_a3fa39118595
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:44.465708+00:00
-- url     : https://prove2.me/theorems/e9feeca7-f34b-5e66-982e-5fea5e499b1b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign sign mul a3fa39118595: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign sign mul a3fa39118595
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign sign mul a3fa39118595 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign sign mul a3fa39118595 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L181-L182

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_sign_mul_a3fa39118595 (x : Matrix (Fin n) (Fin n) ℂ) : Jm ε * (Jm ε * x) = x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«sign_sign_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_sign_mul_a3fa39118595
