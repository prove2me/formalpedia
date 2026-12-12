-- Prove2me | Theorems.hex_f0.hex_16.Thm_PEnergyVectorChromaticSharp_lemma21_bridge_family_eigenvector_identity_all_k_y
-- name    : PEnergyVectorChromaticSharp.lemma21_bridge_family_eigenvector_identity_all_k_y
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:19:35.42599+00:00
-- url     : https://prove2.me/theorems/f016f0e4-1ae4-5964-a93e-a1fb80f43f72
-- title:
--   Lemma21 bridge family eigenvector identity all k y: ! ### Theorem 4, 5, 6: Global p_c = 2 barrier for Lemma 2.1
-- statement:
--   ! ### Theorem 4, 5, 6: Global p_c = 2 barrier for Lemma 2.1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PEnergyVectorChromaticSharp.lemma21_bridge_family_eigenvector_identity_all_k_y` from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L438-L456

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.lemma21_bridge_family_eigenvector_identity_all_k_y
    (k y z eps alpha : Int)
    (hz : (k - 1) * z = 1 - y)
    (hrow0 : eps - (1 - eps) * y = alpha * y)
    (hrowk : (1 - eps) * z + eps * y = alpha) :
    ((1 - eps) * (-y) + eps = alpha * y) ∧
    (eps * (-y) + (1 - eps) * (-z) = -alpha) ∧
    ((1 - eps) + (k - 2 + eps) * (-z) = (k - 1) * alpha * z) := by sorry
