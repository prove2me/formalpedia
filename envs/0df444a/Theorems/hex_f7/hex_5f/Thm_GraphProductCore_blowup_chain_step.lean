-- Prove2me | Theorems.hex_f7.hex_5f.Thm_GraphProductCore_blowup_chain_step
-- name    : GraphProductCore.blowup_chain_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:54:49.607169+00:00
-- url     : https://prove2.me/theorems/f75fa82c-cc0f-5943-9468-051288f57e73
-- title:
--   Blowup chain step (ARR-2026-7BRYM59J4F8W4BZH)
-- statement:
--   Formalized theorem `GraphProductCore.blowup_chain_step` from **Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and Coprime Join Decomposition** (`ARR-2026-7BRYM59J4F8W4BZH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L73-L75

theorem GraphProductCore.blowup_chain_step (a m s1 s2 : Nat) (h : s1 ∣ s2) :
    (a * m * m * s1) ∣ (a * m * m * s2) := by sorry
