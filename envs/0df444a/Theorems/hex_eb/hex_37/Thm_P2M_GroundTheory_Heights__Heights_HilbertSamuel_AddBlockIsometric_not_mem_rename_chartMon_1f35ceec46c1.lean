-- Prove2me | Theorems.hex_eb.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_not_mem_rename_chartMon_1f35ceec46c1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_not_mem_rename_chartMon_1f35ceec46c1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:48.728345+00:00
-- url     : https://prove2.me/theorems/eb370de1-837a-579b-8cf9-326a5a4ded38
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric not mem rename chart Mon 1f35ceec46c1: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric not mem rename char
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric not mem rename chart Mon 1f35ceec46c1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric not mem rename chart Mon 1f35ceec46c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L131-L138

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_not_mem_rename_chartMon_1f35ceec46c1 {N : ℕ} {W : Ideal (MRing (addIdx ι N))} [hW : W.IsPrime] {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨some k, c k⟩ : MRing (addIdx ι N)) ∉ W) (e : K → ℕ) :
    rename (oldV (ι := ι) N) (chartMon c e) ∉ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«not_mem_rename_chartMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_not_mem_rename_chartMon_1f35ceec46c1
