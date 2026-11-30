-- Prove2me | Theorems.hex_ef.hex_2c.Thm_ErdosPaperI_paperI_main_sharp
-- name    : ErdosPaperI.paperI_main_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:03:37.083909+00:00
-- url     : https://prove2.me/theorems/ef2c0c1c-509e-41f4-bb45-af8b3e671545
-- title:
--   Erdos Paper I: paper I main sharp
-- statement:
--   **Paper I, Theorem 1.1 (sharp form).** For every split graph `G`,
--   `|E(G)| − 2 ν₃*(G) ≤ n²/6 + n/2`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L150-L152
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L150-L152

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_30.hex_8c.Thm_PaperI_Split_paperI_main_sharp

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.paperI_main_sharp (G : Split) : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) / 2 := by sorry
