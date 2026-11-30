-- Prove2me | Theorems.hex_fb.hex_f4.Thm_LefebvreVariations_prime_gap_sq_lt_of_le_maximal_gap_80
-- name    : LefebvreVariations.prime_gap_sq_lt_of_le_maximal_gap_80
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:42:51.121239+00:00
-- url     : https://prove2.me/theorems/fbf40952-51e7-4c08-a7d7-ec951eba3ab9
-- title:
--   Lefebvre's variations, No. 326 — on a theme by Cramér: $p_{n+1}-p_n<\sqrt{p_n}$ for $127\le p_n\le 18361375334787046697$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $p_0<p_1<\cdots$ be the primes ($p_0=2$, so $p_{30}=127$). For every $n\ge 30$ with $p_n\le 18361375334787046697$,
--   $$p_{n+1}-p_n<\sqrt{p_n}\qquad\text{equivalently}\qquad (p_{n+1}-p_n)^2<p_n .$$
--   The restriction $n\ge 30$ is sharp: the inequality fails at $p=3,7,23$ and $p=113$ (gap $14>\sqrt{113}$). For $p\ge127$ the worst ratio $(p_{n+1}-p_n)/\sqrt{p_n}$ is $34/\sqrt{1327}\approx 0.933$ at $p_n=1327$; it then decreases to the order of $10^{-6}$ on the table of maximal gaps (the record gap $1550$ at $p_n=18361375334787046697$ has ratio $\approx 3.6\cdot10^{-7}$).
--
--   **Formalization Note** `Nat.nth Nat.Prime n` is the zero-based $n$-th prime; the inequality is stated in `ℕ` as `(p_{n+1} - p_n)^2 < p_n` (the subtraction is harmless since the primes increase), which is equivalent to the real inequality $p_{n+1}-p_n<\sqrt{p_n}$.
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `AndricaConjecture.andrica_up_to_maximal_gap_80` (Andrica's inequality $\sqrt{p_{n+1}}-\sqrt{p_n}<1$ for all $p_n\le 18361375334787046697$), a milestone of `AndricaConjecture.andrica_conjecture`. Write $d=p_{n+1}-p_n$. For $n\ge30$ this statement gives $(d-1)^2\le d^2<p_n\le 4p_n$, hence $d<2\sqrt{p_n}+1$ and Andrica's inequality; for $n<30$ ($p_n\le113$) the claim is a finite check on the first $31$ primes, done in the Lean file. The $\sqrt{p}$ bound has a huge margin over the $2\sqrt p+1$ needed, so this statement is a quantitatively stronger finite statement: an ingredient of the milestone, not a special case.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). A finite-range consequence of the table of maximal prime gaps (OEIS A002386, A005250; T. Oliveira e Silva, S. Herzog, S. Pardi, Math. Comp. 83 (2014) 2033–2060 for primes up to $4\cdot 10^{18}$, extended to $p_n\le18361375334787046697$ by the table cited in the platform milestone, M. Visser). The inequality $p_{n+1}-p_n<\sqrt{p_n}$ for $p_n\ge127$ is a classical stronger-than-Andrica form, implied by Cramér's conjecture ($p_{n+1}-p_n=O(\log^2p_n)$), checked here by a sieve of all primes below $3\cdot10^8$ and, beyond, against the whole table of maximal gaps. Origin of this statement: it is the missing step of a reduction of `AndricaConjecture.andrica_up_to_maximal_gap_80`, a milestone of the mission AndricaConjecture.andrica_conjecture, proved in Lean from this statement by elementary algebra and a finite check of the first $31$ primes.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem prime_gap_sq_lt_of_le_maximal_gap_80 (n : ℕ) (hn : 30 ≤ n)
    (hle : Nat.nth Nat.Prime n ≤ 18361375334787046697) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) ^ 2 < Nat.nth Nat.Prime n := by
  sorry

end LefebvreVariations
