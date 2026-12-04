-- Prove2me | Theorems.hex_f0.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isCompact_wt_le_dd9b0e0f8bd8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isCompact_wt_le_dd9b0e0f8bd8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:30.056591+00:00
-- url     : https://prove2.me/theorems/f052e994-671a-5c3f-ab4d-42c5ffe72683
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Compact wt le dd9b0e0f8bd8: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Compact wt le dd9b0e0f8bd8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Compact wt le dd9b0e0f8bd8 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Compact wt le dd9b0e0f8bd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L58-L75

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isCompact_wt_le_dd9b0e0f8bd8 (ε : Fin n → Bool) (R : ℝ) :
    IsCompact {h : Matrix (Fin n) (Fin n) ℂ | inUJ ε h ∧ wt h ≤ R} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«isCompact_wt_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isCompact_wt_le_dd9b0e0f8bd8
