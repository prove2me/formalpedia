-- Prove2me | Theorems.hex_f6.hex_e9.Thm_Gaps246_enlarged_mass_crt_error
-- name    : Gaps246.enlarged_mass_crt_error
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:48:49.348083+00:00
-- url     : https://prove2.me/theorems/f6e97f91-736c-53dc-a8fb-287e68306c87
-- title:
--   Uniform Chinese remainder error for enlarged Selberg weights
-- statement:
--   For fixed distinct shifts and all sufficiently large $N$, the absolute difference between the sieve mass and its Chinese remainder main term is bounded by the square of the coefficient $\ell^1$ norm, uniformly in the residue class, profile and truncation parameters.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/CRT, Sieve/S1/CRT and Gap246/Sieve/Weight. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
open PrimeGaps PG246Weights Finset
open scoped PrimeGaps.sieveModulus

theorem Gaps246.enlarged_mass_crt_error {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) :
    ∃ T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) → ∀ (v : ZMod (W N)) (δ θ ε : ℝ)
      (F : EuclideanSpace ℝ (Fin k) → ℝ),
      |S₁ h (lambdaEps k N δ θ ε F) N v - massMain k N δ θ ε F| ≤
        coeffNorm k N δ θ ε F ^ 2 := by sorry
