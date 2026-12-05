-- Prove2me | Theorems.hex_dc.hex_0b.Thm_WeilConjectures_Etale_relStepConclusion_of_strictHenselization
-- name    : WeilConjectures.Etale.relStepConclusion_of_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:40:54.675499+00:00
-- url     : https://prove2.me/theorems/dc0bb814-63b0-5b7b-be32-c96ca6a4328e
-- title:
--   The relative step: reduction to a strictly local base
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. The conclusion of the relative step over a ring $B'$ (`RelStepConclusionAt`) is: an affine $U_2$ with an étale $j_2:U_2\to W_{0,B'}$ and a point over $w_0$ such that, with $J:W_{0,B'}\to W_{B'}$, $R^qf'_!(\Lambda_{J\circ j_2}\to\Lambda_J)$ is zero for $q\neq 2$ and, for $q=2$, factors through the constant sheaf $\Lambda$ on $\operatorname{Spec}B'$ with a monomorphism as second factor.
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $W$, $W_0$ affine, $w_0\in W_0$ and $s$ a geometric point of $\operatorname{Spec}B$. If the relative step holds over $\mathcal O^{sh}$ at $w_0$, then it holds over some étale $B$-algebra $B'$ (`RelStepConclusion`): there are an étale ring map $B\to B'$, an affine $U_2$ étale over $W_{0,B'}$ and a point over $w_0$, with the vanishing for $q\neq 2$ and a factorization through $\Lambda$ for $q=2$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, 1.6.9 (passage to the limit and reduction to a strictly local base), PDF p. 361. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the key step for relative curves: first over a strictly henselian base (« To begin with … »), then the factorization over $\Lambda_S$ by the base change theorem, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.relStepConclusion_of_strictHenselization (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0)
    (D : WeilConjectures.P1Proper.ElemFib.ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] [IsAffine W] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (ν : ℕ) (w₀ : W₀)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hSL : WeilConjectures.Etale.RelStepConclusionAt ℓ D e j₀
      (algebraMap B (WeilConjectures.Etale.OSh s)) ν w₀) :
    WeilConjectures.PoincareDuality.FundSucc.RelStepConclusion ℓ D e j₀ ν w₀ := by sorry
