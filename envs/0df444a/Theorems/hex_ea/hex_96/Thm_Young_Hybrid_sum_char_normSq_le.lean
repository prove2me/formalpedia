-- Prove2me | Theorems.hex_ea.hex_96.Thm_Young_Hybrid_sum_char_normSq_le
-- name    : Young.Hybrid.sum_char_normSq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.77912+00:00
-- url     : https://prove2.me/theorems/ea96a51f-cae8-5f7e-aafb-287ad7fec5a2
-- title:
--   Orthogonality of characters mod k over a finite set
-- statement:
--   Orthogonality of the characters mod $k$, for a sum over a finite set: $\sum _\theta  |\sum _n d_n \theta (c_n)|^2 \le  \varphi (k) \sum _{j mod k} |\sum _{c_n = j} d_n|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Discrete`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean#L146-L162

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

open Finset ElliottHalberstam
open Young
open Young.Hybrid
variable {k : ℕ} [NeZero k]

theorem Young.Hybrid.sum_char_normSq_le (t : Finset ℕ) (d : ℕ → ℂ) (c : ℕ → ZMod k) :
    ∑ θ : DirichletCharacter ℂ k, ‖∑ n ∈ t, d n * θ (c n)‖ ^ 2 ≤
      k.totient * ∑ j : ZMod k, ‖∑ n ∈ t with c n = j, d n‖ ^ 2 := by sorry
