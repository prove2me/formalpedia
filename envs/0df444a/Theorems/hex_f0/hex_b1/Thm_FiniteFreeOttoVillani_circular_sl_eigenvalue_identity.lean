-- Prove2me | Theorems.hex_f0.hex_b1.Thm_FiniteFreeOttoVillani_circular_sl_eigenvalue_identity
-- name    : FiniteFreeOttoVillani.circular_sl_eigenvalue_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:17.766899+00:00
-- url     : https://prove2.me/theorems/f0b1fe6c-dba0-53c4-89ce-e152463f1005
-- title:
--   Circular sl eigenvalue identity: (15) Circular Unitary Vieta-Sturm-Liouville eigenvalue identity:
-- statement:
--   (15) Circular Unitary Vieta-Sturm-Liouville eigenvalue identity:
--       m(m - 1) - (d - 1)m = -m(d - m), giving Spec(Hess F_T*) = {k(d-k)/2 : k = 0..d-1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.circular_sl_eigenvalue_identity` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L230-L237

theorem FiniteFreeOttoVillani.circular_sl_eigenvalue_identity (d m : Int) :
    m * (m - 1) - (d - 1) * m = -(m * (d - m)) := by sorry
