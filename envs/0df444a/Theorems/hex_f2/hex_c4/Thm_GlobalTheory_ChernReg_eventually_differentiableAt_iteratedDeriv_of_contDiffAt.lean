-- Prove2me | Theorems.hex_f2.hex_c4.Thm_GlobalTheory_ChernReg_eventually_differentiableAt_iteratedDeriv_of_contDiffAt
-- name    : GlobalTheory.ChernReg.eventually_differentiableAt_iteratedDeriv_of_contDiffAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:09:52.107018+00:00
-- url     : https://prove2.me/theorems/f2c40494-f310-5604-96eb-798d2d3be77b
-- title:
--   Chern Reg: eventually differentiable At iterated Deriv of cont Diff At
-- statement:
--   The Chern Reg construction uses the eventually differentiable At iterated Deriv of cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L17-L28

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}

theorem GlobalTheory.ChernReg.eventually_differentiableAt_iteratedDeriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {t₀ : ℝ} (hu : ContDiffAt ℝ ∞ u t₀) (i : ℕ) :
    ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (iteratedDeriv i u) t := by sorry
