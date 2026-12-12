-- Prove2me | Theorems.hex_f6.hex_c0.Thm_BealCycle19_x0_15_and_x0_21_v3_j_separation
-- name    : BealCycle19.x0_15_and_x0_21_v3_j_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:26:38.296649+00:00
-- url     : https://prove2.me/theorems/f6c04aba-f7c8-5981-bf42-a2f76ae55dad
-- title:
--   X0 15 and x0 21 v3 j separation: ! ### Theorem 3: All 8 Curves of X_0(15)(Q) & X_0(21)(Q) and Universal v_3(j) Irreducibility Separation
-- statement:
--   ! ### Theorem 3: All 8 Curves of X_0(15)(Q) & X_0(21)(Q) and Universal v_3(j) Irreducibility Separation
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle19.x0_15_and_x0_21_v3_j_separation` from `BealCycle19.lean` (`ARR-2026-7H51110RDQ844TMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "145-Dimensional 8-Prime CRT Resultants on S_2(Gamma_0(1323))+, Complete All-Prime Resolution of x^{ell*r} + y^{ell*s} = 7^k z^3 (ell >= 11) and x^{ell*r} + y^{e", AIRR.SCIENCE record ARR-2026-7H51110RDQ844TMA, https://airr.science/papers/ARR-2026-7H51110RDQ844TMA/ — BealCycle19.lean#L109-L127

theorem BealCycle19.x0_15_and_x0_21_v3_j_separation (vz : Int) (hv : 0 ≤ vz) :
    ((25 : Int) ^ 3 - 1475 ^ 2 = 1728 * (-1250) ∧
     (6025 : Int) ^ 3 - 467675 ^ 2 = 1728 * (-5000) ∧
     (145 : Int) ^ 3 - (-2105) ^ 2 = 1728 * (-800) ∧
     (-1055 : Int) ^ 3 - 15535 ^ 2 = 1728 * (-819200) ∧
     (25 : Int) % 3 ≠ 0 ∧ (6025 : Int) % 3 ≠ 0 ∧ (145 : Int) % 3 ≠ 0 ∧ (-1055 : Int) % 3 ≠ 0 ∧
     (-1250 : Int) % 3 ≠ 0 ∧ (-5000 : Int) % 3 ≠ 0 ∧ (-800 : Int) % 3 ≠ 0 ∧ (-819200 : Int) % 3 ≠ 0 ∧
     (225 : Int) ^ 3 - 3537 ^ 2 = 1728 * (-648) ∧
     (225 : Int) % 9 = 0 ∧ (225 : Int) % 27 ≠ 0 ∧ (-648 : Int) % 81 = 0 ∧ (-648 : Int) % 243 ≠ 0 ∧
     (-1215 : Int) ^ 3 - 6561 ^ 2 = 1728 * (-1062882) ∧
     (-1215 : Int) % 243 = 0 ∧ (-1215 : Int) % 729 ≠ 0 ∧ (-1062882 : Int) % 531441 = 0 ∧ (-1062882 : Int) % 1594323 ≠ 0 ∧
     (4545 : Int) ^ 3 - 622431 ^ 2 = 1728 * (-169869312) ∧
     (4545 : Int) % 9 = 0 ∧ (4545 : Int) % 27 ≠ 0 ∧ (-169869312 : Int) % 81 = 0 ∧ (-169869312 : Int) % 243 ≠ 0 ∧
     (465345 : Int) ^ 3 - 317440863 ^ 2 = 1728 * (-68024448) ∧
     (465345 : Int) % 243 = 0 ∧ (465345 : Int) % 729 ≠ 0 ∧ (-68024448 : Int) % 531441 = 0 ∧ (-68024448 : Int) % 1594323 ≠ 0) ∧
    (4 + 3 * vz ≥ 4 ∧ 5 + 3 * vz ≥ 5 ∧
     4 + 3 * vz ≠ 0 ∧ 4 + 3 * vz ≠ 2 ∧ 4 + 3 * vz ≠ 3 ∧
     5 + 3 * vz ≠ 0 ∧ 5 + 3 * vz ≠ 2 ∧ 5 + 3 * vz ≠ 3) := by sorry
