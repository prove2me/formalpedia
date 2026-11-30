-- Prove2me | Theorems.hex_e5.hex_e4.Thm_RecoveryStorage3SUM_Tradeoff_unclean_primes
-- name    : RecoveryStorage3SUM.Tradeoff.unclean_primes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:59:18.215391+00:00
-- url     : https://prove2.me/theorems/e5e45bfc-6635-57b5-889e-8c2576f78a12
-- title:
--   Lemma 4.4: at most $|C^\star|\log D/\log P$ primes make the run unclean for $c$
-- statement:
--   Few primes make a run unclean, counting core of Lemma 4.4, Section 4.1, p.11.
--
--   Let $C^\star\subseteq\mathbb Z$ be the marked set, $c$ a target, and $\mathcal P$ a finite set of primes, all at least $P\ge2$. Suppose $|c'-c|\le D$ for every $c'\in C^\star$, where $D\ge1$. A prime $q$ makes the run unclean for $c$ if some marked $c'\ne c$ satisfies $c'\equiv c\pmod q$. Then
--
--   $$\bigl|\{q\in\mathcal P:\ \exists\,c'\in C^\star,\ c'\ne c,\ q\mid c'-c\}\bigr|\le|C^\star|\cdot\frac{\log D}{\log P}.$$
--
--   This is the proof of Lemma 4.4 in counting form. For each marked $c'\ne c$, Lemma 2.2 bounds the primes with $c'\equiv c$, and a union bound over $C^\star$ follows. With $|C^\star|\le3n^{2-\delta}$, $D=n^{O(1)}$, and $\mathcal P$ the $\Theta(R/\log R)$ primes of the range $[R,2R)$ for $R=n^{2-\delta}\log^3 n$, a uniformly random prime makes the run unclean with probability $O(1/\log^2 n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('For each c' in C* with c' != c, Lemma 2.2 gives Pr[c' = c mod p] = ... union bound'), p.11; Lemma 2.2, p.5

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.4, counting core, p.11: among a set `Pr` of primes, all at least `P ≥ 2`, those
for which the run is unclean for `c` (some marked `c' ∈ C⋆`, `c' ≠ c`, has `c' ≡ c (mod q)`) number
at most `|C⋆| · log D / log P`, where `|c' - c| ≤ D` (`D ≥ 1`) for all marked `c'`: Lemma 2.2's
count for each `c'` plus a union bound over `C⋆`. -/
theorem unclean_primes (Cs : Finset ℤ) (c : ℤ) (D : ℝ) (hD1 : 1 ≤ D) (Pr : Finset ℕ) (P : ℕ)
    (hP : 2 ≤ P) (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q)
    (hD : ∀ c' ∈ Cs, ((c' - c).natAbs : ℝ) ≤ D) :
    ((Pr.filter (fun q : ℕ => ∃ c' ∈ Cs, c' ≠ c ∧ (q : ℤ) ∣ c' - c)).card : ℝ) ≤
      Cs.card * (Real.log D / Real.log P) := by sorry

end RecoveryStorage3SUM.Tradeoff
