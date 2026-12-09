-- Prove2me | Theorems.hex_ec.hex_99.Thm_KoszulWordleCore_sumFinInt_mul_left
-- name    : KoszulWordleCore.sumFinInt_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:08:24.783002+00:00
-- url     : https://prove2.me/theorems/ec9923a9-f080-5137-a7f0-f43625717679
-- title:
--   Sum Fin Int mul left (ARR-2026-0AP007VWQM9T0879)
-- statement:
--   Formalized theorem `KoszulWordleCore.sumFinInt_mul_left` from **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L167-L171

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.sumFinInt_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by sorry
