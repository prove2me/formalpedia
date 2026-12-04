-- Prove2me | Theorems.hex_e8.hex_c7.Thm_MinDegST_Driver_main_trivial_spec
-- name    : MinDegST.Driver.main_trivial_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:12.25749+00:00
-- url     : https://prove2.me/theorems/e8c71b4a-a4ce-5d3f-8864-c03b222cd9b2
-- title:
--   Driver on a graph with at most one vertex
-- statement:
--   On a graph with at most one vertex the main part of the driver writes the empty edge list within 20 steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem main_trivial_spec {Vo n B W Z C K1 K2 c2 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {σ : Regs} {Q : ℕ → Regs → Prop} (hn : n ≤ 1)
    (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h1 : σ 1 = B)
    (hI : ∀ p < 3 + 2 * E.length, 1 ≤ p → σ (B + p) = (([n, E.length] ++ pairs E).getD (p - 1) 0 : ℕ))
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0) (hB : 128 ≤ B)
    (hVo : B + 2 * E.length + 200 ≤ Vo)
    (hQ : ∀ t σ', t ≤ 20 → σ' 1 = ((B + (2 + 2 * E.length) + 100 : ℕ) : ℤ) →
      σ' (B + (2 + 2 * E.length) + 100) = 0 → Q t σ') :
    Runs Vo (mainStmt W Z C K1 K2 c2 P1 P2) σ Q := by
  sorry

end MinDegST.Driver
