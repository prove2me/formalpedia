-- Prove2me | Theorems.hex_ef.hex_04.Thm_WeilConjectures_PoincareDuality_TraceFK_degree_of_class_germ
-- name    : WeilConjectures.PoincareDuality.TraceFK.degree_of_class_germ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:37.937171+00:00
-- url     : https://prove2.me/theorems/ef04591e-2681-5344-a865-90d0aa58a544
-- title:
--   Reading a degree through a germ
-- statement:
--   Let $a:\mathbb Z/m\to C$, $b:\mathbb Z/m\to B$ surjective, $d:B\to D$, $r:T\to D$ injective, $e:T\to\mathbb Z/m$ and $t:B\to C$ be homomorphisms of abelian groups, and $x_0\in T$ with $d(b(1))=r(x_0)$, $e(x_0)=-1$ and $t(b(1))=-a(1)$. If $d(z)=r(x)$, then $t(z)=a(e(x))$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

theorem WeilConjectures.PoincareDuality.TraceFK.degree_of_class_germ (m : ℕ) [NeZero m]
    {B C D T : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup T]
    (a : ULift.{1} (ZMod m) →+ C) (b : ULift.{1} (ZMod m) →+ B)
    (d : B →+ D) (r : T →+ D) (e : T →+ ZMod m) (t : B →+ C)
    (hb : Function.Surjective b) (hr : Function.Injective r) (x₀ : T)
    (hc : d (b ⟨1⟩) = r x₀) (hd : e x₀ = -1) (ht : t (b ⟨1⟩) = -a ⟨1⟩)
    (z : B) (x : T) (h : d z = r x) : t z = a ⟨e x⟩ := by sorry
