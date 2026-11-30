-- Prove2me | Theorems.hex_fc.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_exists_transport
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:45.612313+00:00
-- url     : https://prove2.me/theorems/fcbdc43c-7242-517f-8a65-1c4199fa982d
-- title:
--   Eval Exists: exists transport
-- statement:
--   The Eval Exists construction uses the exists transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L42-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L42-L120

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_transport {E : Type} [Field E] [NumberField E] {Ω W J C X : Type} [Field Ω] [AddCommGroup W]
    [Module Ω W] [Fintype J] [DecidableEq J] (B : Module.Basis J Ω W) (ρ : 𝓞 E →+* Module.End Ω W)
    (R : Subring Ω) (L : Submodule R W) (hL : L = Submodule.span R (Set.range B))
    (hst : ∀ a, ∀ h ∈ L, ρ a h ∈ L) [Field C] [AddCommGroup X] [Module C X]
    (F : Module.Basis J C X) (ψ : R →+* C) :
    ∃ (ρX : 𝓞 E →+* Module.End C X) (ev : L →ₛₗ[ψ] X),
      (∀ (h : L) (i : J) (r : R), B.repr (h : W) i = r → F.repr (ev h) i = ψ r) ∧
      (∀ (j : J) (hj : B j ∈ L), ev ⟨B j, hj⟩ = F j) ∧
      (∀ (a : 𝓞 E) (h : L) (h' : ρ a (h : W) ∈ L), ev ⟨_, h'⟩ = ρX a (ev h)) := by sorry
