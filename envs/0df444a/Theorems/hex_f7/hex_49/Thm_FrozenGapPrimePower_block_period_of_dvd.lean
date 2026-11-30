-- Prove2me | Theorems.hex_f7.hex_49.Thm_FrozenGapPrimePower_block_period_of_dvd
-- name    : FrozenGapPrimePower.block_period_of_dvd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:22:04.794783+00:00
-- url     : https://prove2.me/theorems/f74956ab-d400-5051-931b-317a71ca2f93
-- title:
--   Homogenized cyclotomic divisibility forces block periodicity of a binary mask
-- statement:
--   Let $0<A<D$ be coprime integers, $c$ an integer, $q\ge2$, $m\ge1$, and $v_0,\dots,v_{qm-1}\in\{0,1\}$. Put $\Phi=\sum_{j<q}A^{(q-1-j)m}D^{jm}$ and $T=\sum_{i<qm,\,v_i=1}A^{qm-1-i}D^i$. If $\Phi\mid cT$ and $\gcd(\Phi,c)<D-A$, then $v_i=v_{i+m}$ whenever $i+m<qm$, i.e. the mask has period $m$. Proof: splitting the mask into $q$ blocks of length $m$ with block values $F_j$ and writing $a=A^m$, $d=D^m$, one gets $T=F_{q-1}\Phi+aH$ with $H=\sum_{j<q-1}a^{q-2-j}d^j(F_j-F_{q-1})$. Since $\Phi$ is coprime to $a$, $\Phi\mid\gcd(\Phi,c)|H|$; each block difference is at most $(d-a)/(D-A)$, so $(D-A)|H|<\Phi$, forcing $H=0$. A digit lemma (if $\sum x^{n-1-j}y^je_j=0$ with $x,y$ coprime and $|e_j|<y$ then all $e_j=0$), applied to blocks and then to letters, gives period $m$. For $q$ prime and $m=q^{r-1}$, $\Phi=\Phi_{q^r}(D,A)$ is the homogenized cyclotomic value; this is the prime-power top-factor obstruction for aligned two-block macro words of affine maps with common slope $A$ and denominator $D$ whose intercepts differ by $c$.
-- source:
--   Collatz frozen-gap project (private), prime-power top-factor obstruction.

import Mathlib

namespace FrozenGapPrimePower
theorem block_period_of_dvd (A D c : ℤ) (q m : ℕ) (v : ℕ → Bool) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hq : 2 ≤ q) (hm : 0 < m)
    (hsmall : (Int.gcd (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) c : ℤ) < D - A)
    (hdiv : (∑ j ∈ Finset.range q, A ^ ((q - 1 - j) * m) * D ^ (j * m)) ∣
      c * ∑ i ∈ Finset.range (q * m), (if v i then A ^ (q * m - 1 - i) * D ^ i else 0)) :
    ∀ i, i + m < q * m → v i = v (i + m) := by sorry
end FrozenGapPrimePower
