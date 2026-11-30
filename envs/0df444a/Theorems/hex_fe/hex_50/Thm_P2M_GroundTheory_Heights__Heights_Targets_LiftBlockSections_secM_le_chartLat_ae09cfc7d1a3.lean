-- Prove2me | Theorems.hex_fe.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_secM_le_chartLat_ae09cfc7d1a3
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_secM_le_chartLat_ae09cfc7d1a3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:42.238981+00:00
-- url     : https://prove2.me/theorems/fe5023e8-df65-5ec3-a604-62d7293e082f
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections sec M le chart Lat ae09cfc7d1a3: P2 M Ground Theory Heights  Heights Targets Lift Block Sections sec M le chart Lat ae09cfc7d1a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections sec M le chart Lat ae09cfc7d1a3 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections sec M le chart Lat ae09cfc7d1a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L28-L63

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_secM_le_chartLat_ae09cfc7d1a3 [DecidableEq K] {r : ℕ} (y : (Σ k, ι k) → Ω) (v : Fin r → Ω) (b : K → ℤ)
    (hv : ∀ j, v j ∈ chartLat y b 1) (n : ℕ) :
    secM (addBlock y v) (blockDeg (none : Option K) n) ≤ chartLat y (n • b) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«secM_le_chartLat» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_secM_le_chartLat_ae09cfc7d1a3
