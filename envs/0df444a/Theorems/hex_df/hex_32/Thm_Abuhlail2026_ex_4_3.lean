-- Prove2me | Theorems.hex_df.hex_32.Thm_Abuhlail2026_ex_4_3
-- name    : Abuhlail2026.ex_4_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:01:34.932239+00:00
-- url     : https://prove2.me/theorems/df329edd-2206-56ee-be74-b75bf4d715e2
-- title:
--   Example 4.3: irreducibility and strong irreducibility fail the exchange principle
-- statement:
--   In $S_\vee(N_5^\sharp)$ (14 ideals, 6 subtractive ideals, unique maximal ideal $N_5$), $\{0,a,c\}$ is strongly k-irreducible but not strongly irreducible, $\{0,a\}$ is k-irreducible but not irreducible, the closure does not commute with $\{0,b\}\cap\{0,t\}$, and the semiring is k-bounded and max-subtractive.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Example 4.3

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem ex_4_3 :
    SN5.IsCommutative ∧ SN5.IsUnital ∧
      (∀ I, SN5.IsIdeal I ↔
        I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I)) ∧
      (∀ I, SN5.IsKIdeal I ↔ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨
        I = {0, 1, 2, 3, 4} ∨ I = Set.univ) ∧
      (∀ m, SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4}) ∧
      SN5.IsStronglyKIrreducible {0, 1, 3} ∧ ¬ SN5.IsStronglyIrreducible {0, 1, 3} ∧
      SN5.IsKIrreducible {0, 1} ∧ ¬ SN5.IsIrreducible {0, 1} ∧
      SN5.subClosure ({0, 2} ∩ {0, 4}) ≠ SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} ∧
      ¬ SN5.IsBiNucleus ∧ SN5.IsKBounded ∧ SN5.IsMaxSubtractive := by sorry

end Abuhlail2026
