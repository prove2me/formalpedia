-- Prove2me | Theorems.hex_f7.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_inChart_mul_iff
-- name    : GlobalTheory.CompanionTheory.Ar.CoordBase.inChart_mul_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:30.296091+00:00
-- url     : https://prove2.me/theorems/f72f92fb-a9a6-505d-9547-24157ede82a3
-- title:
--   Coord Base: in Chart mul iff
-- statement:
--   The Coord Base construction uses the in Chart mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L134-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L134-L162

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ M : Type} {x : κ → Ω} {w : M → Ω} {m₀ : M}

theorem GlobalTheory.CompanionTheory.Ar.CoordBase.inChart_mul_iff (hT : CoordTie o ξ x) (hwo : ∀ m, w m ∈ (algebraMap o Ω).range)
    (h0 : w m₀ = 1) {c : κ} {m : M} (hxc : x c ≠ 0) (hwm : w m ≠ 0) {U : X.Opens}
    (hmem : ∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩) (hg : genPt ξ ∈ U)
    {f : Γ(X, U)} (hf : val U hg f = w m) (p : Cpt ξ) :
    InChart ξ (fun j : κ × M => w j.2 * x j.1) (c, m) p ↔
      ∃ hp : p.1 ∈ U, IsUnit (X.presheaf.germ U p.1 hp f) := by sorry
