-- Prove2me | Theorems.hex_e4.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:49:16.597078+00:00
-- url     : https://prove2.me/theorems/e45bb218-c6f1-5efa-ba6e-c669ddd65705
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom gen Pt R c89a5da9409c: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom g
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom gen Pt R c89a5da9409c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Scale scale Hom gen Pt R c89a5da9409c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L50-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtScale.lean#L50-L77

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (x : (Σ k, ι k) → R)
    (V : WedgeVals Pl R) (α : K ⊕ (Ψ × Fin (D.N - 1)) → R) (j : Σ k, Pl.ιY k) :
    scaleHom D α (genPtR Pl x V j) =
      genPtR Pl (fun p => α (Sum.inl p.1) * x p) (fun q m c => α (Sum.inr q) * V q m c) j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointScale».«scaleHom_genPtR» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointScale_scaleHom_genPtR_c89a5da9409c
