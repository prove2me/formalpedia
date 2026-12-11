-- Prove2me | Theorems.hex_ec.hex_60.Thm_AirrF39SrgSedentariness_trinomial_case_A_neg1
-- name    : AirrF39SrgSedentariness.trinomial_case_A_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:26.588994+00:00
-- url     : https://prove2.me/theorems/ec60412e-d766-5f0d-a3fb-77d408a8d685
-- title:
--   Trinomial case A neg1: Exact integer classification of `A = (1 - f^2 - g^2) / (f * g) = -1` for `f, g >= 1`:
-- statement:
--   Exact integer classification of `A = (1 - f^2 - g^2) / (f * g) = -1` for `f, g >= 1`:
--       `f^2 + g^2 = f * g + 1` holds iff `f = 1` and `g = 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.trinomial_case_A_neg1` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L119-L139

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.trinomial_case_A_neg1 (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1) :
    f * f + g * g = f * g + 1 ↔ f = 1 ∧ g = 1 := by sorry
