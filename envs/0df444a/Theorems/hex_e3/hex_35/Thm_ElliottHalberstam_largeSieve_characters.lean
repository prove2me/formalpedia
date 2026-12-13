-- Prove2me | Theorems.hex_e3.hex_35.Thm_ElliottHalberstam_largeSieve_characters
-- name    : ElliottHalberstam.largeSieve_characters
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:00.283508+00:00
-- url     : https://prove2.me/theorems/e335d135-ad99-5e30-b8ca-72529fff0b3b
-- title:
--   The large sieve inequality for Dirichlet characters
-- statement:
--   For $Q \ge 1$, $M \in \mathbb{Z}$, $N \ge 0$ and complex numbers $a_0, \dots, a_{N-1}$,
--   $$\sum_{q \le Q} \frac{q}{\varphi(q)} \mathop{{\sum}^{*}}\limits_{\chi \bmod q} \Big| \sum_{n < N} a_n \chi(M + n) \Big|^2 \le (4N + 5Q^2 + 4) \sum_{n < N} |a_n|^2,$$
--   where $\sum^*$ runs over the primitive characters modulo $q$.
--
--   _Role:_ the main tool for the large moduli in Bombieri–Vinogradov.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L314-L341

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.largeSieve_characters {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
