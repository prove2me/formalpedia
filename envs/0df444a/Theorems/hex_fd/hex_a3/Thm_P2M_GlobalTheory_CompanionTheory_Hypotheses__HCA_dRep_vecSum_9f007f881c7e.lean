-- Prove2me | Theorems.hex_fd.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_vecSum_9f007f881c7e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_vecSum_9f007f881c7e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:20.185376+00:00
-- url     : https://prove2.me/theorems/fda397a3-3b80-5e89-8173-073f32805cd7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA d Rep vec Sum 9f007f881c7e: P2 M Global Theory Companion Theory Hypotheses  HCA d Rep vec Sum 9f007f881c7e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA d Rep vec Sum 9f007f881c7e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA d Rep vec Sum 9f007f881c7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L34-L53

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
import Definitions.hex_91.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SumSquaresComm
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_vecSum_9f007f881c7e {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G)
    {ι : Type} (s : Finset ι) (c : ι → ℝ) (u : ι → H) (hu : ∀ l, IsSmoothVec G π (u l)) :
    IsSmoothVec G π (∑ l ∈ s, c l • u l) ∧
      dRep π X (∑ l ∈ s, c l • u l) = ∑ l ∈ s, c l • dRep π X (u l) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«dRep_vecSum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_vecSum_9f007f881c7e
