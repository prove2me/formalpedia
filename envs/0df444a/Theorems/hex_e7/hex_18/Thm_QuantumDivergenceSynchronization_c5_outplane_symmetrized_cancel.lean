-- Prove2me | Theorems.hex_e7.hex_18.Thm_QuantumDivergenceSynchronization_c5_outplane_symmetrized_cancel
-- name    : QuantumDivergenceSynchronization.c5_outplane_symmetrized_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:38:35.071974+00:00
-- url     : https://prove2.me/theorems/e71817a1-81b3-5f43-af15-b48b80d67afd
-- title:
--   C5 outplane symmetrized cancel: (20) Exact off-diagonal cancellation for symmetrized Petz kernels (B = C) on undirected graphs:
-- statement:
--   (20) Exact off-diagonal cancellation for symmetrized Petz kernels (B = C) on undirected graphs:
--       (A - B + C - D) - (A + B - C - D) = -2*(B - C) = 0 when B = C!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumDivergenceSynchronization.c5_outplane_symmetrized_cancel` from `lean/QuantumDivergenceSynchronization.lean` (`ARR-2026-3BSKHCKFX88CJVDF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Quantum Divergence Synchronization Dichotomy: Hurwitz-Dyson beta-Kahler-Monge-Birkhoff Identities, Petz f-Divergences, Pure-State Power-Fidelity T", AIRR.SCIENCE record ARR-2026-3BSKHCKFX88CJVDF, https://airr.science/papers/ARR-2026-3BSKHCKFX88CJVDF/ â€” lean/QuantumDivergenceSynchronization.lean#L304-L308

theorem QuantumDivergenceSynchronization.c5_outplane_symmetrized_cancel (A B C D : Int) (hBC : B = C) :
    (A - B + C - D) - (A + B - C - D) = 0 := by sorry
