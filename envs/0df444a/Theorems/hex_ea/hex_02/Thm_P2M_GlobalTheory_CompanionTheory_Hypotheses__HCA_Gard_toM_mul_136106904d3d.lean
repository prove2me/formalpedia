-- Prove2me | Theorems.hex_ea.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_mul_136106904d3d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_mul_136106904d3d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:33.778409+00:00
-- url     : https://prove2.me/theorems/ea0296e6-2785-511d-81c8-86f8943dd0d0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M mul 136106904d3d: P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M mul 136106904d3d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M mul 136106904d3d construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard to M mul 136106904d3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L75-L75

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_98.hex_1a.Thm_CompanionTheory_D_gk_admitted_Gard_toM_mul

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_mul_136106904d3d (x y : GT hG hcl) : toM (x * y) = toM x * toM y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«toM_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_mul_136106904d3d
