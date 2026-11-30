-- Prove2me | Theorems.hex_fb.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_lat_coord
-- name    : GlobalTheory.CompanionTheory.Ar.LieVB.lat_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:07:02.186348+00:00
-- url     : https://prove2.me/theorems/fbc5dd7d-c5ad-415c-9a43-9027c2a54200
-- title:
--   Lie VB: lat coord
-- statement:
--   The Lie VB construction uses the lat coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L355-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L355-L393

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B} {ε : B →+* Ω}

theorem GlobalTheory.CompanionTheory.Ar.LieVB.lat_coord (hc : IsChart J J₀) (hd : IsCoord d w) (hε : IsUnitIn J ξ ε) (M : LieModel G ξ E) :
    ∃ Bs : Module.Basis (Fin g) Ω E, ∀ (q : Cpt ξ) (εq : B →+* X.presheaf.stalk q.1),
      IsUnitIn J (T := X.presheaf.stalk q.1) (X.fromSpecStalk q.1) εq → ε = (genMap ξ q).comp εq →
      M.lat q = Submodule.span (regAt ξ q) (Set.range Bs) := by sorry
