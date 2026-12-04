-- Prove2me | Theorems.hex_f5.hex_cc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_bracket_f11482319ae5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_bracket_f11482319ae5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:28.372653+00:00
-- url     : https://prove2.me/theorems/f5ccd0f1-40ab-5805-a348-1660e42f1828
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep bracket f11482319ae5: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep bracket f11482319ae5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep bracket f11482319ae5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep bracket f11482319ae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L120-L134

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_bracket_f11482319ae5 {G : Set (Matrix (Fin n) (Fin n) ℂ)} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (hY : Y ∈ HCSS.lieOf G) :
    dRep π (X * Y - Y * X) v = dRep π X (dRep π Y v) - dRep π Y (dRep π X v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«dRep_bracket» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_bracket_f11482319ae5
