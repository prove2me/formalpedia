-- Prove2me | Theorems.hex_e7.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_span_eigProj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.span_eigProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:54.948911+00:00
-- url     : https://prove2.me/theorems/e765d12a-d39f-4dd9-ba99-e6c2744c43c6
-- title:
--   Hodge Determinant Lattice: span eig Proj
-- statement:
--   The Hodge Determinant Lattice construction uses the span eig Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L211-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L211-L224

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E] {ρ : 𝓞 E →+* Module.End K V} (σ : E →+* K)
variable {X : Submodule A V} {N : ℕ} {t : Fin N → V}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.span_eigProj (h : HT.IsFreeOn ρ X t) :
    Submodule.span K (Set.range fun i => HT.eigProj ρ σ (t i)) = HT.eigSp ρ σ := by sorry
