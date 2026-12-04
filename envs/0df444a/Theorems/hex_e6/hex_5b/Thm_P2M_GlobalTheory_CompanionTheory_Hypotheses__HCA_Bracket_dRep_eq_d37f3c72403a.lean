-- Prove2me | Theorems.hex_e6.hex_5b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_eq_d37f3c72403a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_eq_d37f3c72403a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:36.300254+00:00
-- url     : https://prove2.me/theorems/e65b4197-9f74-544a-9cad-65901f09b033
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep eq d37f3c72403a: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep eq d37f3c72403a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep eq d37f3c72403a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket d Rep eq d37f3c72403a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L78-L81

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_eq_d37f3c72403a (hG : IsLinRed G) (hF : ContDiff ℝ ∞ F)
    (hFv : ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ HCSS.lieOf G) : dRep π X v = fderiv ℝ F one (rightMul X one) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«dRep_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_dRep_eq_d37f3c72403a
