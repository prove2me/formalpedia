-- Prove2me | Theorems.hex_e2.hex_bb.Thm_YM193Core_thm1_elem_sym_divided_diff_cancel
-- name    : YM193Core.thm1_elem_sym_divided_diff_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:48:48.78681+00:00
-- url     : https://prove2.me/theorems/e2bb7b7a-f450-59fe-a2f7-dfc08704365c
-- title:
--   Thm1 elem sym divided diff cancel
-- statement:
--   Theorem 1: Exact Zero-Subtraction Elementary-Symmetric Divided-Difference Cancellation! Set u_a = u_b + d (d >= 0), d_a = Z1 + (u_b + u_c)*Z2 + (u_b*u_c)*Z3, d_b = Z1 + (u_a + u_c)*Z2 + (u_a*u_c)*Z3. Then: (a) d_b = d_a + d * (Z2 + u_c * Z3)           (unweighted: Z1 cancels, d factors!) (b) u_a * d_a = u_b * d_b + d * (Z1 + u_c*Z2) (weighted: Z3 cancels, d factors!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM193Core.thm1_elem_sym_divided_diff_cancel` from `src/lean/Core.lean` (`ARR-2026-3PXESMF1939EBRXQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Elementary-Symmetric Collapse of the SU(3) One-Link Integral, Jensen Exponential-Tilting Enclosures, and Infinite-Volume Mass Gaps for 4D D4 SU(3) Wilson ", AIRR.SCIENCE record ARR-2026-3PXESMF1939EBRXQ, https://airr.science/papers/ARR-2026-3PXESMF1939EBRXQ/ â€” src/lean/Core.lean#L83-L164

theorem YM193Core.thm1_elem_sym_divided_diff_cancel (ub d uc Z1 Z2 Z3 : Nat) :
    let ua := ub + d
    let da := Z1 + (ub + uc) * Z2 + (ub * uc) * Z3
    let db := Z1 + (ua + uc) * Z2 + (ua * uc) * Z3
    (db = da + d * (Z2 + uc * Z3))
    ∧ (ua * da = ub * db + d * (Z1 + uc * Z2)) := by sorry
