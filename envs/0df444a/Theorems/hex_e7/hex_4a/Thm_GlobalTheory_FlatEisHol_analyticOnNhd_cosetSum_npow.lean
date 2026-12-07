-- Prove2me | Theorems.hex_e7.hex_4a.Thm_GlobalTheory_FlatEisHol_analyticOnNhd_cosetSum_npow
-- name    : GlobalTheory.FlatEisHol.analyticOnNhd_cosetSum_npow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:24.566983+00:00
-- url     : https://prove2.me/theorems/e74a6a39-75e0-5a9e-92ad-9374fca17922
-- title:
--   Flat Eis Hol: analytic On Nhd coset Sum npow
-- statement:
--   The Flat Eis Hol construction uses the analytic On Nhd coset Sum npow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetConvolutionContinuation.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetConvolutionContinuation.lean#L18-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_a8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetConvolutionContinuation
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.FlatEisHol
open scoped NNReal

theorem GlobalTheory.FlatEisHol.analyticOnNhd_cosetSum_npow {G : Type} [Group G] (P Γ : Subgroup G) (Φ : G → ℂ) (h : G → ℝ≥0)
    (hpos : ∀ x, 0 < h x) (s₀ : ℂ) (σ₀ : ℝ)
    (hc : ∀ s : ℂ, σ₀ < s.re → ∀ g, GlobalTheory.Eis.CosetConv P Γ (fun x => Φ x * GlobalTheory.Doubling.npow (h x) (s - s₀)) g)
    (g : G) :
    AnalyticOnNhd ℂ (fun s => GlobalTheory.Eis.cosetSum P Γ (fun x => Φ x * GlobalTheory.Doubling.npow (h x) (s - s₀)) g)
      {s : ℂ | σ₀ < s.re} := by sorry
