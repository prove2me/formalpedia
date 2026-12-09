-- Prove2me | Theorems.hex_e5.hex_d0.Thm_TorusFiniteDiffCore_symMod_congruent_and_bounded
-- name    : TorusFiniteDiffCore.symMod_congruent_and_bounded
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:34:19.785229+00:00
-- url     : https://prove2.me/theorems/e5d08e46-89bb-5e3d-83a0-6bf731caf606
-- title:
--   Sym Mod congruent and bounded: Theorem 4 (Universal Torus Symmetric-Rounding Distance Bound):
-- statement:
--   Theorem 4 (Universal Torus Symmetric-Rounding Distance Bound):
--       For EVERY integer a and EVERY modulus m >= 1:
--         (1) m | (a - symMod a m), and
--         (2) -m < 2 * symMod a m <= m (optimal torus representative in (-1/2, 1/2]).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.symMod_congruent_and_bounded` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L297-L318

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.symMod_congruent_and_bounded (a m : Int) (hm : 1 ≤ m) :
    (∃ q : Int, a - symMod a m = m * q) ∧
    (-m < 2 * symMod a m ∧ 2 * symMod a m ≤ m) := by sorry
