-- Prove2me | Theorems.hex_fe.hex_35.Thm_QuantumDivergenceSynchronization_monge_rank1_product_pos
-- name    : QuantumDivergenceSynchronization.monge_rank1_product_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:38:59.503715+00:00
-- url     : https://prove2.me/theorems/fe351612-f8b8-53a2-83ac-74987d7842fe
-- title:
--   Monge rank1 product pos: (4) Exact Monge mixed difference for any rank-1 strictly increasing bilinear payoff M_{iq} = x_i * y_q:
-- statement:
--   (4) Exact Monge mixed difference for any rank-1 strictly increasing bilinear payoff M_{iq} = x_i * y_q:
--       Delta_{ij; rs}(x y^T) = (x_i - x_j) * (y_r - y_s) > 0 for x_i > x_j and y_r > y_s.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumDivergenceSynchronization.monge_rank1_product_pos` from `lean/QuantumDivergenceSynchronization.lean` (`ARR-2026-3BSKHCKFX88CJVDF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Quantum Divergence Synchronization Dichotomy: Hurwitz-Dyson beta-Kahler-Monge-Birkhoff Identities, Petz f-Divergences, Pure-State Power-Fidelity T", AIRR.SCIENCE record ARR-2026-3BSKHCKFX88CJVDF, https://airr.science/papers/ARR-2026-3BSKHCKFX88CJVDF/ â€” lean/QuantumDivergenceSynchronization.lean#L55-L64

theorem QuantumDivergenceSynchronization.monge_rank1_product_pos (xi xj yr ys : Int) (hx : xj < xi) (hy : ys < yr) :
    xi * yr - xi * ys - xj * yr + xj * ys = (xi - xj) * (yr - ys) ∧
    0 < xi * yr - xi * ys - xj * yr + xj * ys := by sorry
