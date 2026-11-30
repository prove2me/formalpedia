-- Prove2me | Theorems.hex_fd.hex_44.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairCoordRing_map_366333a9e8f3
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairCoordRing_map_366333a9e8f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:48.315386+00:00
-- url     : https://prove2.me/theorems/fd4430c5-5833-52e5-904f-db66fcac30f0
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Coord Ring map 366333a9e8f3: P2 M Ground Theory Heights  Heights Numbers DVR pair Coord Ring map 366333a9e8f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Coord Ring map 366333a9e8f3 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Coord Ring map 366333a9e8f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L34-L41

import Mathlib
import Definitions.hex_7a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutSpecialize
import Definitions.hex_0f.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTruncSpecialize
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_93.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutSpecialize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*} [AddCommGroup E]
  [Module Ω E]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairCoordRing_map_366333a9e8f3 {B B' : Type*} [CommRing B] [Algebra Ω B] [CommRing B'] [Algebra Ω B']
    (g : B →ₐ[Ω] B') (y : (Σ k, ι k) → Ω) (w : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E)
    (φ' : Fin M' → Module.Dual Ω E) (u : Fin N → B) (p : Σ o, bundleIdx (bundleIdx ι M) M' o) :
    g (pairCoordRing y w φ φ' u p) = pairCoordRing y w φ φ' (g ∘ u) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairCoordRing_map» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairCoordRing_map_366333a9e8f3
