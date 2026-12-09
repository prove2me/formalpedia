-- Prove2me | Theorems.hex_ec.hex_8e.Thm_ProperDelayMajorization_Herm2_spreadSq_ge_four_offdiag
-- name    : ProperDelayMajorization.Herm2.spreadSq_ge_four_offdiag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:14:10.352512+00:00
-- url     : https://prove2.me/theorems/ec8e90ba-c282-5aa9-b204-3028fe4b9d00
-- title:
--   Spread Sq ge four offdiag: Diagonal-detuning strengthening of Lemma 3.1 (Proposition 3.2):
-- statement:
--   Diagonal-detuning strengthening of Lemma 3.1 (Proposition 3.2):
--       `(λ₁ - λ₂)² ≥ 4 |b|²` with exact excess `(a - c)²`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.Herm2.spreadSq_ge_four_offdiag` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L280-L286

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.Herm2.spreadSq_ge_four_offdiag (Q : Herm2) :
    4 * Q.b.normSq ≤ Q.spreadSq := by sorry
