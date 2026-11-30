-- Prove2me | Theorems.hex_e6.hex_59.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_X_mem_mCoordIdeal_iff_5634046ce961
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_X_mem_mCoordIdeal_iff_5634046ce961
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:44.786891+00:00
-- url     : https://prove2.me/theorems/e659f32d-9715-5082-a899-a2dcfd025a33
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos X mem m Coord Ideal iff 5634046ce961: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos X mem m Coord Ideal iff
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos X mem m Coord Ideal iff 5634046ce961 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos X mem m Coord Ideal iff 5634046ce961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L31-L35

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_X_mem_mCoordIdeal_iff_5634046ce961 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (q : Σ k, ι k) :
    (X q : MRing ι) ∈ mCoordIdeal y ↔ y q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«X_mem_mCoordIdeal_iff» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_X_mem_mCoordIdeal_iff_5634046ce961
