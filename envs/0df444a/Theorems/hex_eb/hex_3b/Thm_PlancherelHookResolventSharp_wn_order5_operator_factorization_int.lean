-- Prove2me | Theorems.hex_eb.hex_3b.Thm_PlancherelHookResolventSharp_wn_order5_operator_factorization_int
-- name    : PlancherelHookResolventSharp.wn_order5_operator_factorization_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:08:58.574997+00:00
-- url     : https://prove2.me/theorems/eb3bd11a-6ee9-5e28-9e8e-181deb24f40c
-- title:
--   Wn order5 operator factorization int: Theorem 4 (Universal for ALL n : Int):
-- statement:
--   Theorem 4 (Universal for ALL n : Int):
--       Exact operator factorization proving Theorem 2.2(b) (L_W[W](n) = 1 for ALL n >= 1)
--       directly from the inverse-square bridge 2(n+j)(W_{n+j}-W_{n+j-1}) = (n+j+1)F_{n+j}-(n+j)F_{n+j-1}
--       and Han-Xiong's order-4 recurrence L_F[F](n) = sum_{i=0}^4 p_i(n) F_{n+i} = -2:
--         2 * L_W[W](n) = (n + 4) * L_F[F](n) - (n + 5) * L_F[F](n + 1) = -2*(n+4) + 2*(n+5) = 2.
--       All 5 exact divisibilities c_j(n) = (n + j) * q_j(n), all 6 F_{n+m} coefficient matches,
--       and the exact RHS (-2)*(n+4) - (-2)*(n+5) = 2 are proved universally over Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.wn_order5_operator_factorization_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L61-L136

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.wn_order5_operator_factorization_int (n : Int) :
    -- (a) Exact divisibility c_j(n) = sum_{r=j}^5 w_r(n) = (n + j) * q_j(n) for j = 1..5
    ((n + 1) * (n^3 + 9*n^2 + 26*n + 24) = n^4 + 10*n^3 + 35*n^2 + 50*n + 24) ∧
    ((n + 2) * (-4*n^3 - 26*n^2 - 34*n + 24) = -4*n^4 - 34*n^3 - 86*n^2 - 44*n + 48) ∧
    ((n + 3) * (6*n^3 + 40*n^2 + 49*n - 60) = 6*n^4 + 58*n^3 + 169*n^2 + 87*n - 180) ∧
    ((n + 4) * (-4*n^3 - 38*n^2 - 116*n - 117) = -4*n^4 - 54*n^3 - 268*n^2 - 581*n - 468) ∧
    ((n + 5) * (n^3 + 15*n^2 + 75*n + 125) = n^4 + 20*n^3 + 150*n^2 + 500*n + 625) ∧
    -- (b) Exact 6-coefficient match: sum_{j=1}^5 q_j(n)*((n+j+1)F_{n+j} - (n+j)F_{n+j-1})
    --     = (n+4)*L_F(n) - (n+5)*L_F(n+1) (cleared of factor 1/2)
    (-(n + 1) * (n^3 + 9*n^2 + 26*n + 24) = (n + 4) * (-n^3 - 6*n^2 - 11*n - 6)) ∧
    ((n + 2) * (n^3 + 9*n^2 + 26*n + 24) - (n + 2) * (-4*n^3 - 26*n^2 - 34*n + 24) =
      (n + 4) * (4*n^3 + 15*n^2 - n - 30) - (n + 5) * (-n^3 - 9*n^2 - 26*n - 24)) ∧
    ((n + 3) * (-4*n^3 - 26*n^2 - 34*n + 24) - (n + 3) * (6*n^3 + 40*n^2 + 49*n - 60) =
      (n + 4) * (-6*n^3 - 25*n^2 - 5*n + 48) - (n + 5) * (4*n^3 + 27*n^2 + 41*n - 12)) ∧
    ((n + 4) * (6*n^3 + 40*n^2 + 49*n - 60) - (n + 4) * (-4*n^3 - 38*n^2 - 116*n - 117) =
      (n + 4) * (4*n^3 + 29*n^2 + 73*n + 72) - (n + 5) * (-6*n^3 - 43*n^2 - 73*n + 12)) ∧
    ((n + 5) * (-4*n^3 - 38*n^2 - 116*n - 117) - (n + 5) * (n^3 + 15*n^2 + 75*n + 125) =
      (n + 4) * (-n^3 - 13*n^2 - 56*n - 80) - (n + 5) * (4*n^3 + 41*n^2 + 143*n + 178)) ∧
    ((n + 6) * (n^3 + 15*n^2 + 75*n + 125) = -(n + 5) * (-n^3 - 16*n^2 - 85*n - 150)) ∧
    -- (c) Exact inhomogeneous RHS: (n + 4) * (-2) - (n + 5) * (-2) = 2 (hence L_W[W](n) = 1)
    ((n + 4) * (-2) - (n + 5) * (-2) = 2) := by sorry
