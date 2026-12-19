-- Prove2me | Theorems.hex_e4.hex_56.Thm_InventoryExperimentBias_lemma_3
-- name    : InventoryExperimentBias.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:21:29.615184+00:00
-- url     : https://prove2.me/theorems/e4567ec0-d325-58ce-a2c7-2b7da3575b57
-- title:
--   Lemma 3 — affine response under no overshoot
-- statement:
--   Under Scenario 1 and Assumptions 1 and 2, for every assignment matrix, item and period, the implemented order-up-to level equals the affine target $\hat\mu_{n,t}(W_{n,t})+\alpha_{n,t}(2(m_n-\hat\lambda_t(W_t))/M_n-1)$ almost surely, so the inventory lower bound is inactive.
--
--   Differences from the source:
--   - encoding: for every assignment realization the lower bound is inactive in every period → for every assignment matrix, almost surely in the exogenous randomness; reason: the induction (PDF p. 26) uses D_{n,t} ≥ μ_{n,t} − α_{n,t}, which the uniform law gives only almost surely; on the null set where a demand function leaves its support the identity can fail; every later result uses Lemma 3 only inside expectations
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Lemma 3, p. 24

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

open MeasureTheory

namespace InventoryExperimentBias

universe u

/-- Lemma 3: no overshoot makes the inventory lower bound inactive, so the implemented stock is
the affine target for every assignment, item and period. The identity holds for every demand
realization in the uniform supports, i.e. almost surely. -/
theorem lemma_3 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    ∀ W n t, ∀ᵐ omega ∂(R.P), R.orderUpTo W n t omega = affineTarget S.uniform W n t := by sorry

end InventoryExperimentBias
