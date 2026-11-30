-- Prove2me | Theorems.hex_f0.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Vert_exists_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.exists_ratio
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:29.046488+00:00
-- url     : https://prove2.me/theorems/f0ee2ae2-a874-5903-843b-3758d6481ed0
-- title:
--   Vert: exists ratio
-- statement:
--   The Vert construction uses the exists ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L138-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L138-L179

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Vert.exists_ratio (y : (Σ k, ι k) → Ω) (hS : IsMultiHomogIdeal (mCoordIdeal y)) {a : K → ℤ} {u : Ω}
    (H : GenUnit y a u) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {A : Subring Ω}
    (hx : ∀ p : Σ k, ι k, y p / y ⟨p.1, c p.1⟩ ∈ A) (L : Type) [Field L] [CharZero L] (π : A →+* L) :
    ∃ b e : A, π b ≠ 0 ∧ π e ≠ 0 ∧ (e : Ω) = u * (∏ k, y ⟨k, c k⟩ ^ (-(a k))) * b := by sorry
