-- Prove2me | Theorems.hex_ee.hex_b4.Thm_GlobalTheory_CentreSmooth_cap_smoothing
-- name    : GlobalTheory.CentreSmooth.cap_smoothing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:10:07.364484+00:00
-- url     : https://prove2.me/theorems/eeb40395-6769-5f4c-bd06-a83c7a1e4dfc
-- title:
--   Centre Smooth: cap smoothing
-- statement:
--   The Centre Smooth construction uses the cap smoothing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L261-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L261-L286

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CentreSmooth.cap_smoothing {α : Lie E a → ℂ} (hα : IsTest (invSet E a) α) (ψ : Sm E a)
    (h : smoothing ν α ψ.1 ∈ Sm E a) (τ : E →+* ℂ) (u : ℂ) :
    (cap τ u ⟨smoothing ν α ψ.1, h⟩).1 = smoothing ν α (cap τ u ψ).1 := by sorry
