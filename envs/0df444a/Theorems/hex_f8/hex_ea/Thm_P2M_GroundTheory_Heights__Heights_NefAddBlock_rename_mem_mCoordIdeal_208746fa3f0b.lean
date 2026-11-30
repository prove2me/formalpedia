-- Prove2me | Theorems.hex_f8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_NefAddBlock_rename_mem_mCoordIdeal_208746fa3f0b
-- name    : P2M_GroundTheory_Heights__Heights_NefAddBlock_rename_mem_mCoordIdeal_208746fa3f0b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:13.917778+00:00
-- url     : https://prove2.me/theorems/f8ea8c22-0d66-4b8d-8261-db3e66af5113
-- title:
--   P2 M Ground Theory Heights  Heights Nef Add Block rename mem m Coord Ideal 208746fa3f0b: P2 M Ground Theory Heights  Heights Nef Add Block rename mem m Coord Ideal 208746fa3f0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Nef Add Block rename mem m Coord Ideal 208746fa3f0b construction uses the P2 M Ground Theory Heights  Heights Nef Add Block rename mem m Coord Ideal 208746fa3f0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L69-L88

import Mathlib
import Definitions.hex_83.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_StatementsGluing
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_6f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefAddBlock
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.NefAddBlock

theorem P2M_GroundTheory_Heights__Heights_NefAddBlock_rename_mem_mCoordIdeal_208746fa3f0b {K K' : Type} [Fintype K] [Fintype K'] (j : K ↪ K')
    {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (y : (Σ k, ι' (j k)) → Ω) (Y : (Σ k', ι' k') → Ω')
    (hY : ∀ k i, Y ⟨j k, i⟩ = algebraMap Ω Ω' (y ⟨k, i⟩))
    {f : Geo.MRing (fun k => ι' (j k))} (hf : f ∈ Geo.mCoordIdeal y) :
    rename (FieldNumbers.blockIncl j ι') f ∈ Geo.mCoordIdeal Y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NefAddBlock».«rename_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_NefAddBlock_rename_mem_mCoordIdeal_208746fa3f0b
