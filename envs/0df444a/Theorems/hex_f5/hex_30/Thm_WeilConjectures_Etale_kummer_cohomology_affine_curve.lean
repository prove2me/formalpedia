-- Prove2me | Theorems.hex_f5.hex_30.Thm_WeilConjectures_Etale_kummer_cohomology_affine_curve
-- name    : WeilConjectures.Etale.kummer_cohomology_affine_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:57.95848+00:00
-- url     : https://prove2.me/theorems/f530bce9-8505-530a-ba72-dca710c44d50
-- title:
--   Kummer theory on an affine smooth curve
-- statement:
--   Let $k$ be an algebraically closed field and $X$ an integral affine scheme, smooth of relative dimension $1$ over $k$ (an affine smooth connected curve), and $n\ge 1$ with $n\neq 0$ in $k$. Then:
--
--   - if $\Gamma(X,\mathcal O)^\times/(\Gamma(X,\mathcal O)^\times)^n$ and the $n$-torsion of $H^1(X,\mathbb G_m)$ are finite, so is $H^1(X_{\mathrm{et}},\mu_n)$;
--   - $H^1(X,\mathbb G_m)/n\cong H^2(X_{\mathrm{et}},\mu_n)$;
--   - $H^q(X_{\mathrm{et}},\mu_n)=0$ for $q\ge 3$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.kummer_cohomology_affine_curve
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) →
      Finite {x : (WeilConjectures.Etale.Gm X).H 1 // n • x = 0} →
        Finite ((WeilConjectures.Etale.mu X n).H 1)) ∧
    Nonempty (((WeilConjectures.Etale.Gm X).H 1 ⧸
        (nsmulAddMonoidHom (α := (WeilConjectures.Etale.Gm X).H 1) n).range) ≃+
      (WeilConjectures.Etale.mu X n).H 2) ∧
    ∀ m : ℕ, Subsingleton ((WeilConjectures.Etale.mu X n).H (m + 3)) := by sorry
