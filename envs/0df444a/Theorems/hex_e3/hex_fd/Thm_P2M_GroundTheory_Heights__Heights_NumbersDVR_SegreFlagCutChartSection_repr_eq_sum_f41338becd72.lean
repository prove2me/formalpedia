-- Prove2me | Theorems.hex_e3.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_repr_eq_sum_f41338becd72
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_repr_eq_sum_f41338becd72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:22.088522+00:00
-- url     : https://prove2.me/theorems/e3fd2248-f9ad-5061-8e2f-910d299fb645
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section repr eq sum f41338becd72: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section repr eq sum f41338be
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section repr eq sum f41338becd72 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section repr eq sum f41338becd72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L104-L108

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_repr_eq_sum_f41338becd72 (w w₁ : Module.Basis (Fin N) Ω E) (v : E) (i : Fin N) :
    w.repr v i = ∑ m, w₁.repr v m * w.repr (w₁ m) i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«repr_eq_sum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_repr_eq_sum_f41338becd72
