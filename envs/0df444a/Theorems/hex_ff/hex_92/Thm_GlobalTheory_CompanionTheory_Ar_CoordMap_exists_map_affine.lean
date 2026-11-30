-- Prove2me | Theorems.hex_ff.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_map_affine
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.exists_map_affine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:01.745229+00:00
-- url     : https://prove2.me/theorems/ff923c89-2b71-5893-add3-78861b001a8d
-- title:
--   Coord Map: exists map affine
-- statement:
--   The Coord Map construction uses the exists map affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L66-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L66-L90

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.exists_map_affine [IsAffine Y] (θ : Spec (CommRingCat.of Ω) ⟶ Y)
    {ζ : Spec (CommRingCat.of Ω') ⟶ W} (hg : IsCptGen ζ) (hall : ∀ q : W, genPt ζ ⤳ q) (i : Ω →+* Ω')
    (h : ∀ (s : Γ(Y, ⊤)) (q : Cpt ζ), i ((val θ).hom s) ∈ regAt ζ q) :
    ∃ g : W ⟶ Y, ζ ≫ g = Spec.map (CommRingCat.ofHom i) ≫ θ := by sorry
