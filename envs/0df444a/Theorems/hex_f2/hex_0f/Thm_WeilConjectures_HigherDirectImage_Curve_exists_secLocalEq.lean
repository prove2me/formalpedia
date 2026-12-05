-- Prove2me | Theorems.hex_f2.hex_0f.Thm_WeilConjectures_HigherDirectImage_Curve_exists_secLocalEq
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:35.773006+00:00
-- url     : https://prove2.me/theorems/f20f6834-5123-5612-b524-fb46a4b2d544
-- title:
--   A section of a smooth curve over a local ring has a local equation
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $R$ be local and $c$ smooth of relative dimension $1$. There are an affine open $V\supseteq\sigma(\operatorname{Spec}R)$ and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval}_V)=(t)$.
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)}
  {σ : Spec (.of R) ⟶ X}

theorem WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq [SmoothOfRelativeDimension 1 c] (hσ : σ ≫ c = 𝟙 _) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) (t : Γ(X, V)),
      RingHom.ker (secEval σ V hσV) = Ideal.span {t} := by sorry
