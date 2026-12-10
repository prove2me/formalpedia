-- Prove2me | Theorems.hex_ec.hex_b4.Thm_YmPotentialScreening_sun_adjoint_dim_identity
-- name    : YmPotentialScreening.sun_adjoint_dim_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:28:42.113114+00:00
-- url     : https://prove2.me/theorems/ecb4bdab-0083-5619-89e7-c94886072af6
-- title:
--   Sun adjoint dim identity: Theorem 3: Exact SU(N) adjoint dimension and structure-constant norm identity for N = k + 2 >= 2:
-- statement:
--   Theorem 3: Exact SU(N) adjoint dimension and structure-constant norm identity for N = k + 2 >= 2:
--       dim(SU(N)) = (k + 2)*(k + 2) - 1 = k*k + 4*k + 3 >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmPotentialScreening.sun_adjoint_dim_identity` from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L105-L113

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.sun_adjoint_dim_identity (k : Nat) :
    (k + 2) * (k + 2) = (k * k + 4 * k + 3) + 1 := by sorry
