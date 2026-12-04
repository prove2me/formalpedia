-- Prove2me | Theorems.hex_fb.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_dRep_db19f50e512e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_dRep_db19f50e512e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:36.564277+00:00
-- url     : https://prove2.me/theorems/fb8e38df-363f-5955-95f7-a36c1b572c9a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep d Rep db19f50e512e: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep d Rep db19f50e512e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep d Rep db19f50e512e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep d Rep db19f50e512e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L96-L116

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
  {F : (Fin n → Fin n → ℂ) → H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_dRep_db19f50e512e (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) (hF : ContDiff ℝ ∞ F)
    (hFv : ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z) {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ HCSS.lieOf G) (hY : Y ∈ HCSS.lieOf G) :
    dRep π X (dRep π Y v) =
      fderiv ℝ (fderiv ℝ F) one (rightMul X one) (rightMul Y one) +
        fderiv ℝ F one (rightMul Y (rightMul X one)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«dRep_dRep» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_dRep_db19f50e512e
