-- Prove2me | Theorems.hex_f9.hex_55.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_dRep_and_isSmoothVec_15d1e6e44596
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_dRep_and_isSmoothVec_15d1e6e44596
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:44:40.674272+00:00
-- url     : https://prove2.me/theorems/f95569b2-5799-5713-aca8-ee7b44656220
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At d Rep and is Smooth Vec 15d1e6e44596: P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At d Rep and is Smooth Vec 15d1e6e4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At d Rep and is Smooth Vec 15d1e6e44596 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At d Rep and is Smooth Vec 15d1e6e44596 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L45-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L45-L80

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open SmoothDeriv

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_dRep_and_isSmoothVec_15d1e6e44596 : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ HCSS.lieOf G),
    HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) v) (dRep π X v) 0 ∧
      IsSmoothVec G π (dRep π X v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«hasDerivAt_dRep_and_isSmoothVec» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_dRep_and_isSmoothVec_15d1e6e44596
