-- Prove2me | Theorems.hex_eb.hex_7f.Thm_Hodge1Core_susp_kn_base_even_sum
-- name    : Hodge1Core.susp_kn_base_even_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:16:46.084237+00:00
-- url     : https://prove2.me/theorems/eb7f9e99-6e66-5b3a-b4d4-6151393753fd
-- title:
--   Susp kn base even sum (ARR-2026-1VRRAEAPB395RVFB)
-- statement:
--   Formalized theorem `Hodge1Core.susp_kn_base_even_sum` from **Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, and Exact Fibonacci-Lucas Wheel and O_{Q(sqrt(3))} Bipyramid Laws** (`ARR-2026-1VRRAEAPB395RVFB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L156-L177

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.susp_kn_base_even_sum (k : Nat) (hk : 2 ≤ k) :
    let n := 2 * k
    let m := n * (n - 1) / 2
    (n - 2) + (m + 3 - 2 * n) + 1 + (n - 2) = m := by sorry
