-- Prove2me | Theorems.hex_f6.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_potOf_826432eaa4f5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_potOf_826432eaa4f5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:01.906132+00:00
-- url     : https://prove2.me/theorems/f6091e18-a61f-5823-9c75-2f7b3acc1e55
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass pot Of 826432eaa4f5: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass p
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass pot Of 826432eaa4f5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Degree Integral mass pot Of 826432eaa4f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L105-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionDegreeIntegral.lean#L105-L126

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_potOf_826432eaa4f5 (hGG : GenDegGeomDeg.Statement) (d : HSMBlockDatum D K ι Ω) {A₀ : HermLine ι}
    (hdeg : A₀.a = unitDeg d.k₀) (h₀ : IsSmoothHerm A₀) :
    mInt d.R.A (fun _ => AnResBridge.potOf d.R A₀) (fun _ => 1) =
      (genDeg (mCoordIdeal d.y) D (unitDeg d.k₀) : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionDegreeIntegral».«mass_potOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_potOf_826432eaa4f5
