-- Prove2me | Theorems.hex_e0.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_add_rest_2bf40cb84ba0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_add_rest_2bf40cb84ba0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:24.71113+00:00
-- url     : https://prove2.me/theorems/e0b94839-7c7b-5287-bf30-ef8f066f0dd1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp add rest 2bf40cb84ba0: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp add rest 2bf40cb84ba0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp add rest 2bf40cb84ba0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp add rest 2bf40cb84ba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L63-L67

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_add_rest_2bf40cb84ba0 (g : K → ℤ) (b : MRingOver S ι) :
    comp g b + ∑ μ ∈ b.support.filter (fun μ => ¬ mdeg μ = g), monomial μ (coeff μ b) = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«comp_add_rest» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_add_rest_2bf40cb84ba0
