-- Prove2me | Theorems.hex_f4.hex_4a.Thm_LucknerPhilpott2026_theorem_2
-- name    : LucknerPhilpott2026.theorem_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:04:23.802625+00:00
-- url     : https://prove2.me/theorems/f44a7846-94aa-5e7e-9c3e-8333923e7d85
-- title:
--   Luckner and Philpott Theorem 2: infinitely many translated unit sensitive Brier primes
-- statement:
--   Let $A$ and $B$ be the explicit $140$-digit numbers of Theorem 2 (they appear in the Lean statement). There are infinitely many primes $p$ of the form $p=Am+B$ with $m\ge0$ such that $p$ is $[0,\infty)$-translated unit sensitive and $p$ is a Brier number.
--
--   Here a positive integer $n$ is **$[0,\infty)$-translated unit sensitive** if for every $d\ge0$ and every digit $c\in\{0,\dots,9\}$ the number $n\cdot10^d-(n\cdot10^d\bmod 10)+c$ (append $d$ zeros, then set the unit digit to $c$) is composite unless it equals $n$.
--
--   An odd $k$ is a **Brier number** if $k\cdot2^n+1$ and $k\cdot2^n-1$ are composite for every $n\ge0$.
--
--   This is Theorem 2 of Luckner and Philpott (2026).
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, Theorem 2.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem theorem_2 :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * m +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) ∧
      (∀ d : ℕ, IsTranslatedUnitSensitive d p) ∧ IsBrier p}.Infinite := by sorry
end LucknerPhilpott2026
