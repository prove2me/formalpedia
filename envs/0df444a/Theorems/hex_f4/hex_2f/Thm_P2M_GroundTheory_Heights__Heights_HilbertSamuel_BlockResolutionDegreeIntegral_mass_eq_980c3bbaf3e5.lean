-- Prove2me | Theorems.hex_f4.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_eq_980c3bbaf3e5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_eq_980c3bbaf3e5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:01.378376+00:00
-- url     : https://prove2.me/theorems/f42ff1be-5037-5572-a4e7-55fb18c80ad4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass eq 980c3bbaf3e5: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass eq 98
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass eq 980c3bbaf3e5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass eq 980c3bbaf3e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L96-L103

import Mathlib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_81.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegreeIntegral
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_89.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionDegreeIntegral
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionDegreeIntegral
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_eq_980c3bbaf3e5 (d : HSMBlockDatum D K ι Ω) {A₀ A₁ : HermLine ι} (hdeg : A₁.a = A₀.a)
    (h₀ : IsSmoothHerm A₀) (h₁ : IsSmoothHerm A₁) (t : ℝ) :
    mInt d.R.A (fun _ => blockInterpPot d A₀ A₁ t) (fun _ => 1) =
      mInt d.R.A (fun _ => AnResBridge.potOf d.R A₀) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionDegreeIntegral».«mass_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_eq_980c3bbaf3e5
