-- Prove2me | Theorems.hex_ee.hex_03.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_66_split_part2
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:35:01.683132+00:00
-- url     : https://prove2.me/theorems/ee0350e8-f5b7-58e9-acb0-3b5cb19c5f08
-- title:
--   Thm case3 66 split part2: Lemma 5.1(b) (Universal 4-Coset (6,6)-Splitting Lemma, second 6-set S_6^(2)):
-- statement:
--   Lemma 5.1(b) (Universal 4-Coset (6,6)-Splitting Lemma, second 6-set S_6^(2)):
--   In any exponent-2 Abelian group, the complementary 6-set also sums to 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part2` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L107-L121

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part2 {α : Type} (G : ElemAbelian2 α)
    (ga gb gc e1 e2 : α) :
    G.add (G.add (G.add (G.add ga e2) (G.add ga (G.add e1 e2)))
                 (G.add (G.add gb e1) (G.add gb (G.add e1 e2))))
          (G.add (G.add gc e1) (G.add gc e2)) = G.zero := by sorry
