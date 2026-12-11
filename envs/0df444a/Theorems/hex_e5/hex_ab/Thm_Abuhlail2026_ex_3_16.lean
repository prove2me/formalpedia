-- Prove2me | Theorems.hex_e5.hex_ab.Thm_Abuhlail2026_ex_3_16
-- name    : Abuhlail2026.ex_3_16
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:01:02.614588+00:00
-- url     : https://prove2.me/theorems/e5ab3fcd-c4d2-5a1d-b4b4-a744bbfad3e9
-- title:
--   Example 3.16: no k-maximal ideal of $(\mathbb N,+,\cdot)$ is maximal
-- statement:
--   For a prime $p$, $p\mathbb N$ is k-maximal but not maximal in $(\mathbb N,+,\cdot)$; $\{0\}\cup[p,\infty)$ is a proper ideal whose subtractive closure is $\mathbb N$; and no k-maximal ideal of $\mathbb N$ is maximal.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Example 3.16

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem ex_3_16 (p : ℕ) (hp : p.Prime) :
    natW.IsKMaximal {n | p ∣ n} ∧ ¬ natW.IsMaximal {n | p ∣ n} ∧
      natW.IsIdeal {n | n = 0 ∨ p ≤ n} ∧ {n | n = 0 ∨ p ≤ n} ≠ Set.univ ∧
      natW.subClosure {n | n = 0 ∨ p ≤ n} = Set.univ ∧
      ∀ m, natW.IsKMaximal m → ¬ natW.IsMaximal m := by sorry

end Abuhlail2026
