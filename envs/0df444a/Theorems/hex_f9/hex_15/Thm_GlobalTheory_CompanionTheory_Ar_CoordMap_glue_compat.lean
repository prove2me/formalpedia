-- Prove2me | Theorems.hex_f9.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_glue_compat
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.glue_compat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:30.747562+00:00
-- url     : https://prove2.me/theorems/f9156b47-1887-4864-9e40-37152cc67044
-- title:
--   Coord Map: glue compat
-- statement:
--   The Coord Map construction uses the glue compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L246-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L246-L277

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
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.glue_compat (hg' : IsCptGen ξ') (hall : ∀ q, genPt ξ' ⤳ q) {c d : κ}
    (V₁ V₂ : X'.Opens) (ζ₁ : Spec (CommRingCat.of Ω') ⟶ V₁.toScheme)
    (ζ₂ : Spec (CommRingCat.of Ω') ⟶ V₂.toScheme) (hζ₁ : ζ₁ ≫ V₁.ι = ξ') (hζ₂ : ζ₂ ≫ V₂.ι = ξ')
    (hV₁ : ∀ q, q ∈ V₁ → InChart ξ' (fun k => i (x k)) c ⟨q, hall q⟩)
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁)
    (hmem₁ : ∀ q, q ∈ U₁ ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩)
    (G₁ : V₁.toScheme ⟶ X) (G₂ : V₂.toScheme ⟶ X) (hG₁ : ∀ w, G₁ w ∈ U₁)
    (hG₂ : ∀ w, ∃ h : genPt ξ ⤳ G₂ w, InChart ξ x d ⟨G₂ w, h⟩)
    (hd₁ : Dominates ζ₁ ξ G₁ i) (hd₂ : Dominates ζ₂ ξ G₂ i) :
    pullback.fst V₁.ι V₂.ι ≫ G₁ = pullback.snd V₁.ι V₂.ι ≫ G₂ := by sorry
