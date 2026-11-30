-- Prove2me | Theorems.hex_f2.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_core
-- name    : GlobalTheory.CompanionTheory.Ar.AlgPoly.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:01.465925+00:00
-- url     : https://prove2.me/theorems/f2cba240-f424-41a1-b2c5-9c7779e28985
-- title:
--   Alg Poly: core
-- statement:
--   The Alg Poly construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L148-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L148-L221

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.AlgPoly.core {Ω' : Type} [Field Ω'] {y : (Σ k, ι k) → Ω} (hy : Birational y) (i : Ω →+* Ω') (α : Ω')
    (m : Polynomial Ω) (hsep : IsCoprime m (Polynomial.derivative m)) (hroot : Polynomial.eval₂ i α m = 0) :
    ∃ (n : ℕ) (c : ℕ → MRing ι) (a : K → ℕ) (G : MRing ι) (b : K → ℕ),
      (∀ j, IsMultiHomog (c j) a) ∧ IsMultiHomog G b ∧ G ∉ mCoordIdeal y ∧
      (∑ j ∈ Finset.range (n + 1), i (aeval y (c j)) * α ^ j = 0) ∧
      ∀ w ∈ mcPts (mCoordIdeal y), eval w (map (Int.castRingHom ℂ) G) ≠ 0 → ∀ τ : ℂ,
        ∑ j ∈ Finset.range (n + 1), eval w (map (Int.castRingHom ℂ) (c j)) * τ ^ j = 0 →
        ∑ j ∈ Finset.range (n + 1), (j : ℂ) * eval w (map (Int.castRingHom ℂ) (c j)) * τ ^ (j - 1) ≠ 0 := by sorry
