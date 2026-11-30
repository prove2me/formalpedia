-- Prove2me | Theorems.hex_e7.hex_d2.Thm_HypergraphUnreliability_FPRAS_logLower_bounds
-- name    : HypergraphUnreliability.FPRAS.logLower_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:13:33.066141+00:00
-- url     : https://prove2.me/theorems/e7d23799-821a-40b2-9243-3e15e9a7da7e
-- title:
--   Lemma 7.1 (analytic part): $0\le T'\le\log(B/A)<H_0$ and $\log(B/A)-T'\le\eta$
-- statement:
--   Lemma 7.1 (the analytic part): the rational lower approximation of a logarithm.
--
--   Let $A,B$ be integers with $0<A<B$, let $T=\log(B/A)$, and let $\eta>0$ be rational. Let $j$ be the integer with $2^j\le\lfloor B/A\rfloor<2^{j+1}$, and put $y=B/(2^jA)\in[1,2)$. For $x\ge1$ let
--   $$L_J(x)=2\sum_{i<J}\frac{z^{2i+1}}{2i+1},\qquad z=\frac{x-1}{x+1},$$
--   and let $J\ge1$ be the least integer with $3(j+1)9^{-J}\le\eta$. The rational $T'=j\,L_J(2)+L_J(y)$ satisfies
--   $$0\ \le\ T'\ \le\ T\ <\ H_0,\qquad T-T'\ \le\ \eta,$$
--   where $H_0=b+1$ and $b$ is the binary length of $B$.
--
--   This is the numerical content of Lemma 7.1: $T'$ is the horizon used by the common-probability sampler in place of $T=\log(1/p)$. The bound $T<H_0$ keeps the Euler step $h=T'/L$ small. The statement that $T'$ is computable in polynomial time is the other half of the lemma.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §7.1, Lemma 7.1 and its proof (p. 8); the approximation logLower of definition HypergraphUnreliability_FPRAS_RationalApprox.

import Mathlib
import Definitions.hex_5c.hex_69.Def_HypergraphUnreliability_FPRAS_RationalApprox

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem logLower_bounds (A B : ℕ) (η : ℚ) (hA : 0 < A) (hAB : A < B) (hη : 0 < η) :
    0 ≤ ((logLower A B η : ℚ) : ℝ) ∧ ((logLower A B η : ℚ) : ℝ) ≤ Real.log ((B : ℝ) / A) ∧
      Real.log ((B : ℝ) / A) < ((Nat.size B + 1 : ℕ) : ℝ) ∧
      Real.log ((B : ℝ) / A) - ((logLower A B η : ℚ) : ℝ) ≤ (η : ℝ) := by sorry

end HypergraphUnreliability.FPRAS
