-- Prove2me | Theorems.hex_ee.hex_af.Thm_TorusFiniteDiffCore_fwdDiff_ipow_vanish
-- name    : TorusFiniteDiffCore.fwdDiff_ipow_vanish
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:34:45.928666+00:00
-- url     : https://prove2.me/theorems/eeafc768-1797-512f-903c-942404393fcb
-- title:
--   Fwd Diff ipow vanish: Theorem 2 (Universal Finite-Difference Vanishing on Monomials of Degree < k):
-- statement:
--   Theorem 2 (Universal Finite-Difference Vanishing on Monomials of Degree < k):
--       For EVERY degree d < k and EVERY point x : Int, Delta^k (t |-> t^d)(x) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.fwdDiff_ipow_vanish` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L193-L209

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.fwdDiff_ipow_vanish (k d : Nat) (hdk : d < k) (x : Int) :
    fwdDiff k (fun t => ipow t d) x = 0 := by sorry
