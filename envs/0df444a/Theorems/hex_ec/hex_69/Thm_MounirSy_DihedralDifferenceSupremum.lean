-- Prove2me | Theorems.hex_ec.hex_69.Thm_MounirSy_DihedralDifferenceSupremum
-- name    : MounirSy.DihedralDifferenceSupremum
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T14:14:42.288344+00:00
-- url     : https://prove2.me/theorems/ec697edd-f161-5dcf-8347-90a3339aa001
-- title:
--   Sharp difference characteristic of finite dihedral groups (Banakh–Gavrylkiv, Question 10)
-- statement:
--   For a finite group $G$, let $\Delta(G)$ be the minimum size of a set $A$ such that $AA^{-1}=G$. Write $D_{2n}$ for the dihedral group of order $2n$ (in Mathlib, `DihedralGroup n`). Prove
--   $$\sup_{n\ge1}\frac{\Delta(D_{2n})}{\sqrt{2n}} = \frac{\Delta(D_{22})}{\sqrt{22}} = \frac{8}{\sqrt{22}}.$$
--   This is [Question 10 of Banakh and Gavrylkiv](https://arxiv.org/pdf/1704.02472#page=4).
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.5.0/results/015-dihedral/Dihedral.lean#L866-L914

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Analysis.Real.Sqrt

theorem MounirSy.DihedralDifferenceSupremum :
    let δ (n : ℕ) := sInf {k : ℕ | ∃ A : Finset (DihedralGroup n),
      (∀ g, ∃ a ∈ A, ∃ b ∈ A, g = a * b⁻¹) ∧ A.card = k}
    let f (n : ℕ) := (δ n : ℝ) / Real.sqrt (2*(n:ℝ))
    sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ f n = x} = f 11 ∧ f 11 = 8 / Real.sqrt 22 := by sorry
