-- Prove2me | Theorems.hex_e6.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_flagGenericPoint_rename_d6c2fa138b3b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_flagGenericPoint_rename_d6c2fa138b3b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:47.595831+00:00
-- url     : https://prove2.me/theorems/e6ead487-d314-44a1-8486-778ca4c4bea6
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map flag Generic Point rename d6c2fa138b3b: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map flag
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map flag Generic Point rename d6c2fa138b3b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map flag Generic Point rename d6c2fa138b3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L87-L96

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
variable {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
variable {H : HodgeData D} (B : AdaptedBasis H)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_flagGenericPoint_rename_d6c2fa138b3b (f : MRing ι) :
    mConeMap (Pl.flagGenericPoint B) (rename Pl.xV f) =
      rename (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))) (MvPolynomial.map Pl.ofΩHom (mConeMap D.y f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerData».«mConeMap_flagGenericPoint_rename» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_flagGenericPoint_rename_d6c2fa138b3b
