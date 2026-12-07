-- Prove2me | Theorems.hex_fb.hex_11.Thm_GlobalTheory_CompanionTheory_RSZeta_lintegral_lowW_lt_top
-- name    : GlobalTheory.CompanionTheory.RSZeta.lintegral_lowW_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:20.482326+00:00
-- url     : https://prove2.me/theorems/fb11dd6a-d7cc-513f-a712-0763bb1bc795
-- title:
--   RSZeta: lintegral low W lt top
-- statement:
--   The RSZeta construction uses the lintegral low W lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L107-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L107-L141

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.lintegral_lowW_lt_top {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} {H : G2 → ℂ}
    (hG : Ad3.R.G1a) (h0 : Set0 μ 𝓕 mK 𝓓) (hH : Aut H) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ g in 𝓕 ∩ {g | Dt g < 1}, lowW H σ g ∂μ < ∞ := by sorry
