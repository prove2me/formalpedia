-- Prove2me | Theorems.hex_e7.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_herm_exp_injective_5bde514d6269
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_herm_exp_injective_5bde514d6269
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:05.7868+00:00
-- url     : https://prove2.me/theorems/e7492bf5-43d3-5dae-9322-8222300b12d8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth herm exp injective 5bde514d6269: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth herm exp injective 5bde514d6269
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth herm exp injective 5bde514d6269 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth herm exp injective 5bde514d6269 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L171-L173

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
open scoped Matrix.Norms.L2Operator

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_herm_exp_injective_5bde514d6269 {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (h : NormedSpace.exp A = NormedSpace.exp B) : A = B := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«herm_exp_injective» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_herm_exp_injective_5bde514d6269
