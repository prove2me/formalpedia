-- Prove2me | Theorems.hex_f8.hex_51.Thm_Airr_801954_SignedHermitianBN_a_pi7_poly_lb
-- name    : Airr_801954.SignedHermitianBN.a_pi7_poly_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:03:39.360595+00:00
-- url     : https://prove2.me/theorems/f8512ff9-e52b-5955-bb04-0811bb045d42
-- title:
--   A pi7 poly lb: Exact minimal polynomial bracket for a = 2*cos(pi/7) (a^3 - a^2 - 2*a + 1 = 0):
-- statement:
--   Exact minimal polynomial bracket for a = 2*cos(pi/7) (a^3 - a^2 - 2*a + 1 = 0):
--       a in (18019/10000, 18020/10000) implies u = a^2 + a - 2 < 30492/10000 and u^2/14 < 2/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_801954.SignedHermitianBN.a_pi7_poly_lb` from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L248-L251

theorem Airr_801954.SignedHermitianBN.a_pi7_poly_lb :
    (18019 : Int) ^ 3 - 18019 ^ 2 * 10000 - 2 * 18019 * 10000 ^ 2 + 10000 ^ 3 < 0 := by sorry
