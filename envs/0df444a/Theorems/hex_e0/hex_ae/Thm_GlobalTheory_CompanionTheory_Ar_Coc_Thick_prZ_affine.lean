-- Prove2me | Theorems.hex_e0.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_prZ_affine
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Thick.prZ_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:18:11.748131+00:00
-- url     : https://prove2.me/theorems/e0aea327-c691-5207-9111-484aaa992edf
-- title:
--   Thick: pr Z affine
-- statement:
--   The Thick construction uses the pr Z affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L250-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean#L250-L288

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (m : ℕ)

theorem GlobalTheory.CompanionTheory.Ar.Coc.Thick.prZ_affine (U : (pullback G.hom x).Opens) (hU : IsAffineOpen U) (f : Γ(Ym G x m, prZ G x m ⁻¹ᵁ U)) :
    ∃! c : Fin (m + 1) → Γ(pullback G.hom x, U),
      f = ∑ i, ((prZ G x m).app U).hom (c i) * dltOn G x m _ ^ (i : ℕ) := by sorry
