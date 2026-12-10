-- Prove2me | Theorems.hex_dd.hex_d0.Thm_AirrF40EseCriticalDimension_n6_exact_coefficient_identity
-- name    : AirrF40EseCriticalDimension.n6_exact_coefficient_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:45:10.60522+00:00
-- url     : https://prove2.me/theorems/ddd0245c-96b5-569a-a07b-ffd28bbc51c7
-- title:
--   N6 exact coefficient identity: Exact coefficient identity for `n = 6` (`1 = nu1 < nu2 < nu3`):
-- statement:
--   Exact coefficient identity for `n = 6` (`1 = nu1 < nu2 < nu3`):
--       `nu3*(nu3^2 - 1)*nu2 - nu2*(nu2^2 - 1)*nu3 = nu2*nu3*(nu3^2 - nu2^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF40EseCriticalDimension.n6_exact_coefficient_identity` from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L53-L67

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.n6_exact_coefficient_identity (nu2 nu3 : Nat) (h2 : nu2 ≥ 3) (hlt : nu2 < nu3) :
    nu2 * nu3 * (nu3 * nu3 - nu2 * nu2) + nu2 * (nu2 * nu2 - 1) * nu3 =
    nu3 * (nu3 * nu3 - 1) * nu2 := by sorry
