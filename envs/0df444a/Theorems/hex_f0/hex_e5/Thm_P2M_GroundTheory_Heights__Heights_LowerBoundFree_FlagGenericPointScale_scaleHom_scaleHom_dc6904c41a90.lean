-- Prove2me | Theorems.hex_f0.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:49:22.129852+00:00
-- url     : https://prove2.me/theorems/f0e55268-fee3-5762-be4b-4dd05359dd2c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom scale Hom dc6904c41a90: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom scale Hom dc6904c41a90 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom scale Hom dc6904c41a90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L38-L46

import Mathlib
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_23.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtScale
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointScale
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {R : Type} [CommRing R]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90 (D : ComponentData II Ψ K ι Ω E) (s t : K ⊕ (Ψ × Fin (D.N - 1)) → R)
    (h : ∀ β, t β * s β = 1) (p : MvPolynomial (GV D) R) : scaleHom D s (scaleHom D t p) = p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointScale».«scaleHom_scaleHom» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_scaleHom_dc6904c41a90
