-- Prove2me | Theorems.hex_f2.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_exists_isFlagPair_14ad5b6ff44d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_exists_isFlagPair_14ad5b6ff44d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:37.014588+00:00
-- url     : https://prove2.me/theorems/f2b7bbeb-d698-48e6-8c55-cb0f5bf42036
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence exists is Flag Pair 14ad5b6ff44d: P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence exists is
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence exists is Flag Pair 14ad5b6ff44d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Plain Value Independence exists is Flag Pair 14ad5b6ff44d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPlainValueIndep.lean#L68-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPlainValueIndep.lean#L68-L92

import Mathlib
import Definitions.hex_71.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerAlt
import Definitions.hex_37.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreExtra
import Definitions.hex_55.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_TwoExpansionsExample
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_99.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPlainValueIndep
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagPlainValueIndependence

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_exists_isFlagPair_14ad5b6ff44d (hF : FlagPairCharacterisation.Statement.{0, 0, 0})
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
    {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {x : (Σ k, ι k) → Ω}
    {d N : ℕ} (hN : 0 < N) {V : Type} [AddCommGroup V] [Module Ω V]
    {E E' : ReciprocityTheory.ChartRestriction.G.Geo.ChartBundle O (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.mseg x) N V} {ϖ : O}
    (hϖ : Irreducible ϖ) (hM : IsModelOver (pointIdeal O x) d)
    (φ : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagPair O x E E') :
    ∃ w w' : Module.Basis (Fin N) Ω V, IsFlagPair ϖ x E E' w w' φ.deg φ.deg' φ.f φ.g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagPlainValueIndependence».«exists_isFlagPair» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPlainValueIndependence_exists_isFlagPair_14ad5b6ff44d
