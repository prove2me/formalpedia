-- Prove2me | Theorems.hex_dc.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_differentiableAt_entries_exp_smul_4072fd4772c6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_differentiableAt_entries_exp_smul_4072fd4772c6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:10.671572+00:00
-- url     : https://prove2.me/theorems/dcd6d4f0-e36b-5b04-813b-5990f1d501c8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA differentiable At entries exp smul 4072fd4772c6: P2 M Global Theory Companion Theory Hypotheses  HCA differentiable At entries exp smul 4072fd4772c6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA differentiable At entries exp smul 4072fd4772c6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA differentiable At entries exp smul 4072fd4772c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionConjugation.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionConjugation.lean#L8-L17

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_98.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugation
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_differentiableAt_entries_exp_smul_4072fd4772c6 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    DifferentiableAt ℝ
      (fun t : ℝ => (Matrix.of.symm (NormedSpace.exp (t • X)) : Fin n → Fin n → ℂ)) s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«differentiableAt_entries_exp_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_differentiableAt_entries_exp_smul_4072fd4772c6
