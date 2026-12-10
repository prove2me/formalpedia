-- Prove2me | Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ChernReg_contDiffOn_jet
-- name    : GlobalTheory.ChernReg.contDiffOn_jet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:07:57.001734+00:00
-- url     : https://prove2.me/theorems/f3f9dab1-f41b-5447-8a00-471b826bd2e6
-- title:
--   Chern Reg: cont Diff On jet
-- statement:
--   The Chern Reg construction uses the cont Diff On jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L68-L76

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_8f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetric
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ} {U : Set (V d)} {b : V d → Matrix (Fin d) (Fin d) ℂ}

theorem GlobalTheory.ChernReg.contDiffOn_jet (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ)
    (hU : IsOpen U) (hb : ∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U) (hu : ∀ v ∈ U, IsUnit (b v).det) (n : ℕ) :
    ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d))) := by sorry
