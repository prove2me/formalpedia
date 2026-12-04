-- Prove2me | Theorems.hex_f2.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_supp_local_d3e8f5fcaded
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_supp_local_d3e8f5fcaded
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:03:34.213488+00:00
-- url     : https://prove2.me/theorems/f2f69908-03f8-5a1b-925f-d0decb759997
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard supp local d3e8f5fcaded: P2 M Global Theory Companion Theory Hypotheses  HCA Gard supp local d3e8f5fcaded
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard supp local d3e8f5fcaded construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard supp local d3e8f5fcaded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L115-L128

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_23.hex_a3.Thm_CompanionTheory_D_gk_admitted_Gard_supp_local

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
open MeasureTheory Topology Set Filter CompanionTheory.D.gk.admitted.Gard
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable {hG : IsLinRed G} {hcl : IsClosed G}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_supp_local_d3e8f5fcaded {f : Matrix (Fin n) (Fin n) ℂ → ℝ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hS : IsCompact S) (hd : ∀ B ∈ S, B.det ≠ 0) (hfS : ∀ y, f y ≠ 0 → y ∈ S) (g₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ 𝓝 g₀, ∃ C : Set (GT hG hcl), IsCompact C ∧ ∀ g ∈ U, ∀ x ∉ C, f (toM x⁻¹ * g) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«supp_local» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_supp_local_d3e8f5fcaded
