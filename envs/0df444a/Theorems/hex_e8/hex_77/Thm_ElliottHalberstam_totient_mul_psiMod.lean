-- Prove2me | Theorems.hex_e8.hex_77.Thm_ElliottHalberstam_totient_mul_psiMod
-- name    : ElliottHalberstam.totient_mul_psiMod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:45:06.930276+00:00
-- url     : https://prove2.me/theorems/e8770531-79df-5c0d-b446-3ed16ac24b7d
-- title:
--   φ(q)ψ(x; q, a) = Σ_χ χ̄(a)ψ(x, χ)
-- statement:
--   For $q \ge 1$, real $x$ and a unit $a \in (\mathbb{Z}/q)^\times$,
--   $$\varphi(q)\,\psi(x;q,a) = \sum_{\chi \bmod q}\overline{\chi(a)}\,\psi(x,\chi),$$
--   where $\psi(x;q,a) = \sum_{n\le x,\,n\equiv a}\Lambda(n)$ and $\psi(x,\chi) = \sum_{n \le x}\Lambda(n)\chi(n)$ (`psiChar`).
--
--   _Role:_ expresses primes in a progression through character sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterExpansion.lean#L25-L40

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.totient_mul_psiMod {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℂ) * (psiMod x q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ := by sorry
