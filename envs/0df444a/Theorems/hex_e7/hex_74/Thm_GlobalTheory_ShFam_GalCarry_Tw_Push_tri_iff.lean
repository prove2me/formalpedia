-- Prove2me | Theorems.hex_e7.hex_74.Thm_GlobalTheory_ShFam_GalCarry_Tw_Push_tri_iff
-- name    : GlobalTheory.ShFam.GalCarry.Tw.Push.tri_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:17:09.913617+00:00
-- url     : https://prove2.me/theorems/e7748855-f5d2-54e9-bd5b-f34a6a07eefb
-- title:
--   Push: tri iff
-- statement:
--   The Push construction uses the tri iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L273-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L273-L302

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.ShFam.GalCarry.Tw
variable {Z : Model Xo c β} (T : Tw Z)
variable {R : Type} [CommRing R] {φ φ' : c.F →+* R} {x x' : Sp R ⟶ Z.X}

theorem GlobalTheory.ShFam.GalCarry.Tw.Push.tri_iff {T : Tw Z} {f : EigFrame Z φ x} {f' : EigFrame Z φ' x'} (h : T.Push f f') {R' : Type} [CommRing R']
    {ψ : R →+* R'} {χ χ' : c.F →+* R'} {y y' : Sp R' ⟶ Z.X} {g : EigFrame Z χ y} {g' : EigFrame Z χ' y'}
    (hg : T.Push g g') {t t' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → R'ˣ} (ht : ∀ τ i, t (T.emb τ) (T.ix i) = t' τ i) :
    f.Tri ψ g t ↔ f'.Tri ψ g' t' := by sorry
