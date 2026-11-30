-- Prove2me | Theorems.hex_fa.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_exists_toSpec
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_toSpec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:20.440281+00:00
-- url     : https://prove2.me/theorems/fa78897c-ad94-5a69-b969-019e42ccf5ca
-- title:
--   Loc Model: exists to Spec
-- statement:
--   The Loc Model construction uses the exists to Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L60-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L60-L101

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_toSpec [IsLocallyNoetherian X] (hall : ∀ q : X, genPt ξ ⤳ q) (hG : IsCptGen ξ) {R : Type} [CommRing R]
    (f : R →+* Ω) (hreg : ∀ (a : R) (q : Cpt ξ), f a ∈ regAt ξ q) :
    ∃ t : X ⟶ Spec (CommRingCat.of R), ξ ≫ t = Spec.map (CommRingCat.ofHom f) ∧
      ∀ (p : Cpt ξ) (ρ : R →+* X.presheaf.stalk p.1), (∀ a, genMap ξ p (ρ a) = f a) →
        X.fromSpecStalk p.1 ≫ t = Spec.map (CommRingCat.ofHom ρ : CommRingCat.of R ⟶ X.presheaf.stalk p.1) := by sorry
