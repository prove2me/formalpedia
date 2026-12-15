-- Prove2me | Theorems.hex_fe.hex_a3.Thm_RamanujanLostNotebook_PartI_entry_6_5_1_sphere
-- name    : RamanujanLostNotebook.PartI.entry_6_5_1_sphere
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:44:59.847236+00:00
-- url     : https://prove2.me/theorems/fea3a69b-0876-56a1-92e6-e8a973d3a859
-- title:
--   Bauer–Muir transformation with nonnegative $k$, convergence on the Riemann sphere
-- statement:
--   This is the corrected form of Entry 6.5.1 of Ramanujan's Lost Notebook, Part I, an instance of the Bauer–Muir transformation. The two continued fractions of the entry converge to the same point of the Riemann sphere $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$; the common value may be $\infty$.
--
--   Let $k\ge 0$ be real and let $q\in\mathbb C$ with $|q|<1$ and $\operatorname{Re} q>0$. Put
--
--   $$
--   \alpha=\frac{1+\sqrt{1+4k}}{2},\qquad \beta=\frac{-1+\sqrt{1+4k}}{2},
--   $$
--
--   and consider the continued fractions
--
--   $$
--   L=\cfrac{1}{1+\cfrac{k+q}{1+\cfrac{k+q^2}{1+\cdots}}},\qquad
--   R=\cfrac{1}{\alpha+\cfrac{q}{\alpha+\beta q+\cfrac{q^2}{\alpha+\beta q^2+\cdots}}}.
--   $$
--
--   For a continued fraction $d_0+\cfrac{u_1}{d_1+\cfrac{u_2}{d_2+\cdots}}$ let $A_n,B_n$ be its continuants: $A_{-1}=1$, $A_0=d_0$, $B_{-1}=0$, $B_0=1$ and $X_n=d_nX_{n-1}+u_nX_{n-2}$ for $X\in\{A,B\}$ and $n\ge1$. The $n$-th approximant of the reciprocal fraction $1/(d_0+\cdots)$ is $B_n/A_n$, read as the point $\infty\in\widehat{\mathbb C}$ when $A_n=0$.
--
--   **Theorem.** There is a point $w\in\widehat{\mathbb C}$ such that the approximants of $L$ and the approximants of $R$ both converge to $w$ in the topology of the Riemann sphere.
--
--   **Why this node replaces `RamanujanLostNotebook.PartI.entry_6_5_1`.** That node asks for a common *finite* limit $z\in\mathbb C$, and in that form the statement is false: for $k=100/9801$ there is a point $q^*\approx 0.67085+0.73591\,i$ with $|q^*|<1$ and $\operatorname{Re}q^*>0$ at which the approximants of both fractions tend to $\infty$ (the common value of the two fractions is a quotient of $q$-series whose denominator vanishes at $q^*$). The book's proof obtains convergence from Van Vleck's theorem, that is, convergence in the extended complex plane, where $\infty$ is an admissible value. With that notion of convergence, which is the one stated here, the entry holds on the whole domain $k\ge0$, $|q|<1$, $\operatorname{Re}q>0$.
--
--   The identity says that the Bauer–Muir transform $R$ of $L$ has the same value as $L$, including at the poles of that value.
--
--   **Formalization Note** The Riemann sphere is Mathlib's one-point compactification `OnePoint ℂ`, and the approximant sequence is `ch6SphereConvergent u d` (built from `ch6Continuants`). The left fraction has $u_n=k+q^n$ and $d_n=1$; the right one has $u_n=q^n$, $d_0=\alpha$ and $d_n=\alpha+\beta q^n$ for $n\ge1$.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.5.1, p. 162, eq. (6.5.1). Corrected form of the node RamanujanLostNotebook.PartI.entry_6_5_1: convergence in the extended complex plane (the sense of Van Vleck's theorem used in the book's proof) instead of a finite limit.

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_40.hex_54.Def_RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent

namespace RamanujanLostNotebook.PartI
theorem entry_6_5_1_sphere (k : ℝ) (hk : 0 ≤ k) (q : ℂ) (hq : ‖q‖ < 1) (hre : 0 < q.re) :
    let al : ℂ := ((1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ)
    let be : ℂ := ((-1 + Real.sqrt (1 + 4 * k)) / 2 : ℝ)
    ∃ w : OnePoint ℂ,
      Filter.Tendsto (ch6SphereConvergent (fun n => (k : ℂ) + q ^ n) (fun _ => 1))
        Filter.atTop (nhds w) ∧
      Filter.Tendsto (ch6SphereConvergent (fun n => q ^ n)
        (fun n => if n = 0 then al else al + be * q ^ n)) Filter.atTop (nhds w) := by sorry
end RamanujanLostNotebook.PartI
