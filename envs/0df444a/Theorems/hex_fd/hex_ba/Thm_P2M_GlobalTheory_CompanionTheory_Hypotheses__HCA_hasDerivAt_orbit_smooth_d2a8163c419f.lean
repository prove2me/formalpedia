-- Prove2me | Theorems.hex_fd.hex_ba.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_orbit_smooth_d2a8163c419f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_orbit_smooth_d2a8163c419f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:15.508779+00:00
-- url     : https://prove2.me/theorems/fdbab728-3b52-5bf2-aa18-d8103beb121e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At orbit smooth d2a8163c419f: P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At orbit smooth d2a8163c419f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At orbit smooth d2a8163c419f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA has Deriv At orbit smooth d2a8163c419f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L116-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L116-L133

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_orbit_smooth_d2a8163c419f (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {u : H}
    (hu : IsSmoothVec G π u) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (s : ℝ) :
    HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) u) (π (NormedSpace.exp (s • X)) (dRep π X u)) s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«hasDerivAt_orbit_smooth» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasDerivAt_orbit_smooth_d2a8163c419f
