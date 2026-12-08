-- Prove2me | Theorems.hex_e2.hex_a6.Thm_ApproxNashCore_sumFin_mul_right
-- name    : ApproxNashCore.sumFin_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:04:33.233498+00:00
-- url     : https://prove2.me/theorems/e2a61f7c-5e41-5944-ae58-055d86fe97ee
-- title:
--   Sum Fin mul right (ARR-2026-5N6JS427YN8X7R1F)
-- statement:
--   Formalized theorem `ApproxNashCore.sumFin_mul_right` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria** (`ARR-2026-5N6JS427YN8X7R1F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L26-L32

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by sorry
