-- Prove2me | Theorems.hex_ed.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_scale_552a0265081f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_scale_552a0265081f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:37.712865+00:00
-- url     : https://prove2.me/theorems/ed36d2be-d254-53b5-9d78-0d9af7cbcf68
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral scale 552a0265081f: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral scale 552a0265
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral scale 552a0265081f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope pts Integral scale 552a0265081f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L70-L82

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_scale_552a0265081f (P : Ideal (MRing ι)) {e : ℕ} (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (c c' : ℝ) :
    ptsIntegral P (fun j z => c * φ j z) (fun z => c' * g z) = c' * c ^ e * ptsIntegral P φ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«ptsIntegral_scale» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_scale_552a0265081f
