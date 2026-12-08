-- Prove2me | Theorems.hex_f6.hex_fd.Thm_GlobalTheory_ThK_InfB_continuous_integral_of_bound
-- name    : GlobalTheory.ThK.InfB.continuous_integral_of_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:28:58.807396+00:00
-- url     : https://prove2.me/theorems/f6fd90bd-1926-5a40-92a1-0efda4206594
-- title:
--   Inf B: continuous integral of bound
-- statement:
--   The Inf B construction uses the continuous integral of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenUnfolding.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenUnfolding.lean#L15-L41

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
import Definitions.hex_7b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTripleStatement
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenUnfolding
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfB

theorem GlobalTheory.ThK.InfB.continuous_integral_of_bound {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {Y : Type} [MeasurableSpace Y]
    {μ : Measure Y} (Φ : SchwartzMap D ℂ → Y → ℂ) (hlin : ∀ φ ψ y, Φ (φ - ψ) y = Φ φ y - Φ ψ y)
    (s : Finset (ℕ × ℕ)) (C : ℝ) (h : Y → ℝ) (hh : Integrable h μ) (hm : ∀ φ, AEStronglyMeasurable (Φ φ) μ)
    (hb : ∀ φ y, ‖Φ φ y‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ D ℂ)) φ * h y) :
    Continuous fun φ => ∫ y, Φ φ y ∂μ := by sorry
