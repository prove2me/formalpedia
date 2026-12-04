-- Prove2me | Theorems.hex_fc.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_irr_family_9898c974701a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_irr_family_9898c974701a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:40.62158+00:00
-- url     : https://prove2.me/theorems/fccf1394-6f2e-508a-ba88-ad0ea889d3b1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists irr family 9898c974701a: P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists irr family 9898c974701a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists irr family 9898c974701a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists irr family 9898c974701a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L45-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L45-L85

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Isotypic
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_irr_family_9898c974701a (hG : IsLinRed G) (hA : IsAdmOn G π) (m : ℕ) :
    ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → Module.finrank ℂ S = m → IsKStable G π S →
      ∃ F : Set (Submodule ℂ H), F.Finite ∧ (∀ I ∈ F, IsIrrK G π I) ∧ S ≤ sSup F := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Isotypic».«exists_irr_family» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_irr_family_9898c974701a
