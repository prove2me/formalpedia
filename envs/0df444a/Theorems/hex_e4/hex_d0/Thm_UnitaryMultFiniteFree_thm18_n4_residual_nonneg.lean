-- Prove2me | Theorems.hex_e4.hex_d0.Thm_UnitaryMultFiniteFree_thm18_n4_residual_nonneg
-- name    : UnitaryMultFiniteFree.thm18_n4_residual_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:12:18.152431+00:00
-- url     : https://prove2.me/theorems/e4d0dfb5-a823-57f9-b143-4db9002386bc
-- title:
--   Thm18 n4 residual nonneg (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm18_n4_residual_nonneg` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L387-L422

theorem UnitaryMultFiniteFree.thm18_n4_residual_nonneg (x1 x2 y1 y2 : Int)
    (hy1 : 0 ≤ y1)
    (hKu : 0 ≤ 9 * x2 - 8 * x1)
    (hda : 0 ≤ 4 * x1 - 3 * x2) (hdb : 0 ≤ 4 * y1 - 3 * y2) :
    0 ≤ 24 * (36 * (x2 * y2) - 32 * (x1 * y2) - 32 * (x2 * y1) + 32 * (x1 * y1))
        - (36 * x2 - 32 * x1) * (36 * y2 - 32 * y1) := by sorry
