-- Prove2me | Theorems.hex_ff.hex_1a.Thm_WeilConjectures_Etale_exists_trace_surjective_closedPoint_loc
-- name    : WeilConjectures.Etale.exists_trace_surjective_closedPoint_loc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:09.57157+00:00
-- url     : https://prove2.me/theorems/ff1a23b6-c82c-5bcf-9588-1b5c4cf583b2
-- title:
--   A trace on the degree-two generator, surjective at the closed point (local form)
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$.
--
--   Let $K$ be algebraically closed, $B$ a finitely generated $K$-algebra with $\ell$ invertible, $W$ affine with an étale $u:W\to\mathbb A^1_B$ such that $f\circ e=\mathrm{pr}\circ u$ and $\pi\circ e$ is $u$ followed by $\mathbb A^1_B\subset\mathbb P^1_B$, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ closed over the geometric point $s$ of $\operatorname{Spec}B$, and $J:W_{0,\mathcal O^{sh}}\to W_{\mathcal O^{sh}}$. There is $\tau:R^2f'_!\Lambda_J\to\Lambda$ (constant sheaf on $\operatorname{Spec}\mathcal O^{sh}$) such that, for every geometric point $c:\mathcal O^{sh}\to\Omega$ over the closed point and every affine $U$ with an étale $j:U\to W_{0,\mathcal O^{sh}}$ having a point over $w_0$, the map $\tau\circ R^2f'_!(\Lambda_{J\circ j}\to\Lambda_J)$ is surjective on stalks at $\operatorname{Spec}\Omega$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.exists_trace_surjective_closedPoint_loc (ℓ : ℕ)
    [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B)))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀)
    (hw₀ : IsClosed ({w₀} : Set W₀)) {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    ∃ τ : (bcHigher D e (algebraMap B (OSh s)) 2).obj
        (shriekGen ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) ν) ⟶
        const (Spec (OSh s)) (Lam.{0} ℓ ν),
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω)
        (_ : ∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s))
        {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j]
        [IsAffine U] (y : U), pullback.fst j₀ _ (j y) = w₀ →
        Function.Surjective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map
          ((bcHigher D e (algebraMap B (OSh s)) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j ν) ≫ τ)) := by sorry
