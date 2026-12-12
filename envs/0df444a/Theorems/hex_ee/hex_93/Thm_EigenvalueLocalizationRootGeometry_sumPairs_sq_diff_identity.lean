-- Prove2me | Theorems.hex_ee.hex_93.Thm_EigenvalueLocalizationRootGeometry_sumPairs_sq_diff_identity
-- name    : EigenvalueLocalizationRootGeometry.sumPairs_sq_diff_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:00:44.424291+00:00
-- url     : https://prove2.me/theorems/ee933890-006a-58e3-af97-056186be360a
-- title:
--   Sum Pairs sq diff identity (ARR-2026-3M8AWFEGVQ8A08AW)
-- statement:
--   Formalized theorem `EigenvalueLocalizationRootGeometry.sumPairs_sq_diff_identity` from **Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds, Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity** (`ARR-2026-3M8AWFEGVQ8A08AW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L247-L266

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.sumPairs_sq_diff_identity (x : Nat → Int) :
    ∀ n : Nat, sumPairs (fun i j => (x i - x j) ^ 2) n = (n : Int) * sum1 (fun i => x i ^ 2) n - (sum1 x n) ^ 2 := by sorry
