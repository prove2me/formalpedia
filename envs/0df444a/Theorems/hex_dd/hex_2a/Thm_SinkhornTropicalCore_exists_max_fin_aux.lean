-- Prove2me | Theorems.hex_dd.hex_2a.Thm_SinkhornTropicalCore_exists_max_fin_aux
-- name    : SinkhornTropicalCore.exists_max_fin_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:04:33.252086+00:00
-- url     : https://prove2.me/theorems/dd2a3ccc-5559-5175-bb88-f161f932d074
-- title:
--   Exists max fin aux: Auxiliary lemma: every nonempty finite prefix of `Fin n` attains a maximum value
-- statement:
--   Auxiliary lemma: every nonempty finite prefix of `Fin n` attains a maximum value.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.exists_max_fin_aux` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L42-L69

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.exists_max_fin_aux {n : Nat} (d : Fin n → Int) :
    ∀ (k : Nat), k < n → ∃ i : Fin n, i.val ≤ k ∧ ∀ j : Fin n, j.val ≤ k → d j ≤ d i := by sorry
