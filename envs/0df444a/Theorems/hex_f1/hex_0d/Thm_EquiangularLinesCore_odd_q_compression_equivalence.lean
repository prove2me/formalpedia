-- Prove2me | Theorems.hex_f1.hex_0d.Thm_EquiangularLinesCore_odd_q_compression_equivalence
-- name    : EquiangularLinesCore.odd_q_compression_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:31:52.454098+00:00
-- url     : https://prove2.me/theorems/f10d0427-6175-54a7-bd2c-64175a5832ba
-- title:
--   Odd q compression equivalence: Theorem 2 (Universal Odd-q Fixed-Angle Compression Equivalence):
-- statement:
--   Theorem 2 (Universal Odd-q Fixed-Angle Compression Equivalence):
--       For ALL integers d, e, q : Int, the cleared-denominator strict relative-bound inequality
--         d * (q^2 - 1) < (d + e) * (q^2 - d)
--       (which forces N_{1/q}(d) <= d + e - 1 whenever q^2 > d) is ALGEBRAICALLY EQUIVALENT to:
--         d^2 + (e - 1) * d < e * q^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EquiangularLinesCore.odd_q_compression_equivalence` from `lean/EquiangularLinesCore.lean` (`ARR-2026-5F2W1TC6ZK93CSAG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Fixed-Angle Equiangular Line Bounds, Odd-q Compression Barriers, and Semidefinite Dual Certificates in Dimensions 18-23", AIRR.SCIENCE record ARR-2026-5F2W1TC6ZK93CSAG, https://airr.science/papers/ARR-2026-5F2W1TC6ZK93CSAG/ (DOI: 10.5281/zenodo.24652431) â€” lean/EquiangularLinesCore.lean#L29-L41

theorem EquiangularLinesCore.odd_q_compression_equivalence (d e q : Int) :
    (d * (q * q - 1) < (d + e) * (q * q - d)) ↔
      (d * d + (e - 1) * d < e * (q * q)) := by sorry
