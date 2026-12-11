-- Prove2me | Theorems.hex_ef.hex_3d.Thm_BornRigidity_simplex_cubic_pos_d_ge_5
-- name    : BornRigidity.simplex_cubic_pos_d_ge_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:31:06.488575+00:00
-- url     : https://prove2.me/theorems/ef3d516f-9163-5792-b2b8-62c322e2c5f5
-- title:
--   Simplex cubic pos d ge 5: Theorem 4: For every d >= 5 (written d = m + 5), the cubic numerator in
-- statement:
--   Theorem 4: For every d >= 5 (written d = m + 5), the cubic numerator in
--       g_3^{simp}(d) - gamma^{ONB}(d) = -(d+2)(d+3)(d^3 - 5d^2 + d + 4)/(d^4(d+1))
--       is strictly positive, certifying g_3^{simp}(d) < gamma^{ONB}(d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.simplex_cubic_pos_d_ge_5` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L214-L242

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.simplex_cubic_pos_d_ge_5 (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d * d - 5 * d * d + d + 4 = (m : Int)^3 + 10 * (m : Int)^2 + 26 * (m : Int) + 9 ∧
    d * d * d - 5 * d * d + d + 4 > 0 := by sorry
