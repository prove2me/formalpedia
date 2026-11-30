-- Prove2me | Theorems.hex_f0.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_trace_of_comb
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.trace_of_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:59.146323+00:00
-- url     : https://prove2.me/theorems/f0e82bf2-519c-52c0-8f67-631c7acc7060
-- title:
--   CPoint: trace of comb
-- statement:
--   The CPoint construction uses the trace of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReduceLatticeActionToResidue.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReduceLatticeActionToResidue.lean#L46-L58

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_05.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeActionToResidue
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint
variable {E : Type} [Field E] [NumberField E]
variable {Ω Vs C : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs] [Field C]

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.trace_of_comb {R : Subring Ω} {g : ℕ} {ℓ : Fin g → Vs} (hl : LinearIndependent Ω ℓ)
    (hs : Submodule.span Ω (Set.range ℓ) = ⊤) (f : Module.End Ω Vs) (x : Fin g → Fin g → R)
    (hx : ∀ j, f (ℓ j) = comb ℓ (x j)) :
    LinearMap.trace Ω Vs f = ((∑ j, x j j : R) : Ω) := by sorry
