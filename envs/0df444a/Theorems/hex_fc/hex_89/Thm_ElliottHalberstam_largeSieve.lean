-- Prove2me | Theorems.hex_fc.hex_89.Thm_ElliottHalberstam_largeSieve
-- name    : ElliottHalberstam.largeSieve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:53.92528+00:00
-- url     : https://prove2.me/theorems/fc8986f9-b915-5d6b-aa9f-450283e68b33
-- title:
--   The analytic large sieve inequality
-- statement:
--   **The large sieve inequality.** If the $\alpha _r$ are $\delta $-separated modulo $1$, then $\sum _r |\sum _{n < N} a_n e((M + n) \alpha _r)|^2 \le  (4N + 5/\delta  + 4) \sum _{n < N} |a_n|^2$.
--
--   **Role.** Classical large sieve material from the ErdosMath repository's ElliottHalberstam formalisation, used here by the hybrid large sieve in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L447-L455

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

theorem ElliottHalberstam.largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ range N, a n * eC ((M + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
