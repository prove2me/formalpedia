-- Prove2me | Theorems.hex_fb.hex_74.Thm_CartanKillingDeligneQuantumRicci_g2_exact_quadratic_bracket
-- name    : CartanKillingDeligneQuantumRicci.g2_exact_quadratic_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:29:05.582271+00:00
-- url     : https://prove2.me/theorems/fb743b94-54bf-581e-8d66-da43e918ad5e
-- title:
--   G2 exact quadratic bracket: Theorem 19: Exact quadratic minimal polynomial localization for `G_2`:
-- statement:
--   Theorem 19: Exact quadratic minimal polynomial localization for `G_2`:
--   `P_{G_2}(x) = 240 x^2 - 644 x + 129` has discriminant `4 * 18181 > 0`, both roots
--   strictly positive, and its smaller root `(161 - sqrt(18181))/120` lies strictly in
--   `(2180/10000, 2181/10000) ⊂ (0, 1/4)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.g2_exact_quadratic_bracket` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L475-L485

theorem CartanKillingDeligneQuantumRicci.g2_exact_quadratic_bracket :
    let P (p q : Int) := 240 * p * p - 644 * p * q + 129 * q * q
    161 * 161 - 60 * 129 = 18181 ∧
    P 2180 10000 > 0 ∧
    P 2181 10000 < 0 ∧
    2181 * 120 < 161 * 10000 := by sorry
