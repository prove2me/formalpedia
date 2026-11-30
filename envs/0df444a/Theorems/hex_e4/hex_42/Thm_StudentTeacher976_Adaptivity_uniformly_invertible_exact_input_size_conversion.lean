-- Prove2me | Theorems.hex_e4.hex_42.Thm_StudentTeacher976_Adaptivity_uniformly_invertible_exact_input_size_conversion
-- name    : StudentTeacher976.Adaptivity.uniformly_invertible_exact_input_size_conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:27:01.172711+00:00
-- url     : https://prove2.me/theorems/e442422f-7689-5013-a433-ffa5a4dd5284
-- title:
--   Uniform polynomial-time recovery of exact construction lengths
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing and unary polynomial-time computable. Suppose that for some real $\varepsilon>0$,
--
--   $$
--   1\le g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   There are a constant $d$ and unary polynomial-time functions $p,m,u$ such that, for every $n\ge0$,
--
--   $$
--   1\le p(n)\le(n+1)^d,\qquad m(n)=n\,p(n),\qquad u(m(n))=n.
--   $$
--
--   The total scalar decoder has the explicit quotient definition
--
--   $$
--   u(s)=\left\lfloor\frac{s}{g(\max\{1,s\})}\right\rfloor\qquad(s\ge0).
--   $$
--
--   The width $p$ is nondecreasing and the raw length $m$ is strictly increasing. At every positive $n$, $g(n)\le p(n)=g(m(n))$ and $p(n)$ is the least positive solution of $k=g(nk)$. Eventual unboundedness of $g$ implies the same for $p$.
--
--   This is the source exact size conversion together with a uniform scalar left inverse on its construction lengths. All three functions have actual uniform polynomial-time realizations, and the recovery equation includes the empty length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3 p19, n=m/r(m) and raw block lengths; AppendixA pp39–40, m=n*p(n), p(n)=g(m). Derived total uniform scalar inverse, using the mission empty-resource convention g(max(1,s)) and the existing native unary division program.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniformly_invertible_exact_input_size_conversion (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m u : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧ PolyTimeLength u ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀s : ℕ,u s=s/resource g s) ∧ (∀n : ℕ,u (m n)=n) ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by sorry
