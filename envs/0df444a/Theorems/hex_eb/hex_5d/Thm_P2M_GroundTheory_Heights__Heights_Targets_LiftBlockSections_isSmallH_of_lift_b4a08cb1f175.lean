-- Prove2me | Theorems.hex_eb.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_isSmallH_of_lift_b4a08cb1f175
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_isSmallH_of_lift_b4a08cb1f175
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:38.46245+00:00
-- url     : https://prove2.me/theorems/eb5d4c0c-b481-53a1-baec-3931c1dc12b6
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections is Small H of lift b4a08cb1f175: P2 M Ground Theory Heights  Heights Targets Lift Block Sections is Small H of lift b4a08cb1f175
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections is Small H of lift b4a08cb1f175 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections is Small H of lift b4a08cb1f175 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L96-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L96-L217

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_isSmallH_of_lift_b4a08cb1f175 [DecidableEq K] {r : ℕ} {y : (Σ k, ι k) → Ω} {v : Fin r → Ω} {N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {a : ℕ}
    {B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (addIdx ι r)} (hB : B.a = unitDeg (none : Option K))
    (hv : ∀ j, v j ∈ chartLat y N.a a)
    (hmet : ∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), ∀ j,
      secNormAt y N a (v j) (basePart₂ z) * B.h z = ‖z ⟨none, j⟩‖)
    (hlift : ∀ w ∈ mcPts (mCoordIdeal y), ∃ z ∈ mcPts (mCoordIdeal (addBlock y v)), basePart₂ z = w)
    {n : ℕ} {s : Ω} (hs : IsSmallH (mCoordIdeal (addBlock y v)) (addBlock y v) B n s) :
    IsSmallH (mCoordIdeal y) y N (a * n) s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«isSmallH_of_lift» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_isSmallH_of_lift_b4a08cb1f175
