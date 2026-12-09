-- Prove2me | Theorems.hex_f0.hex_54.Thm_FrontierF134_johnson_even_tail_div
-- name    : FrontierF134.johnson_even_tail_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:01.54919+00:00
-- url     : https://prove2.me/theorems/f0542c8c-d37b-5812-a2d6-efe9916e49d7
-- title:
--   Johnson even tail div: 8. Johnson graph J(n,2) distance invariant factor divisibility for even n >= 4: 2 | (n - 2)
-- statement:
--   8. Johnson graph J(n,2) distance invariant factor divisibility for even n >= 4: 2 | (n - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.johnson_even_tail_div` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L61-L63

theorem FrontierF134.johnson_even_tail_div (k : Nat) (hk : 2 ≤ k) :
    2 ∣ (2 * k - 2) := by sorry
