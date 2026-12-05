-- Prove2me | Theorems.hex_e0.hex_26.Thm_WeilConjectures_Etale_compactTransfer_fibreClass_eq_cornerStalk
-- name    : WeilConjectures.Etale.compactTransfer_fibreClass_eq_cornerStalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:26:56.300901+00:00
-- url     : https://prove2.me/theorems/e0264357-165c-5439-8c59-cedd8813f01c
-- title:
--   The fibre class of a transferred class is the affine corner germ
-- statement:
--   For $q:Z\to S$, a geometric point $s$ of $S$ and $z\in H^r(Z,F)$, the fibre class of $z$ at $s$ (Lean `higherFibreClass`) is the germ at $s$ of the global section of $R^rq_*F$ defined by $z$. Let $\rho:A\to\Omega$ with $\Omega$ algebraically closed, $j:U\to P$ an open immersion, $p:P\to\mathbb P^1_A$ finite with $p\circ j$ flat and locally of finite presentation and equal to $u:U\to\mathbb A^1_A$ followed by $\mathbb A^1_A\subset\mathbb P^1_A$, and $z\in H^2(P,j_!\Lambda)$. The fibre class at $\operatorname{Spec}\Omega$ (for $\pi_A$) of the transfer with supports of $z$ (through the chart coefficients) equals the affine germ built from $z$ by the finite trace and excision (Lean `curveGlobalFiniteCornerToAffineStalk`).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_1c.hex_e2.Def_WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

set_option autoImplicit false
open WeilConjectures WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.compactTransfer_fibreClass_eq_cornerStalk (ℓ : ℕ) [Fact ℓ.Prime]
    {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ P1 A) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (u : U ⟶ Spec (.of (Polynomial A))) (hΓ : j ≫ p = u ≫ P1.ιU A) (ν : ℕ)
    [NeZero (ℓ ^ (ν + 1))] (z : (compactH j 2).obj ((CurveTr.Dsh ℓ U).obj ν)) :
    higherFibreClass (P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 _
        (compactTransfer j p ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial A)))).obj ν))
          ((compactH j 2).map (chartCoeff u (P1.ιU A) j p hΓ ((CurveTr.Lseq ℓ).obj ν)) z)) =
      curveGlobalFiniteCornerToAffineStalk ρ (ℓ ^ (ν + 1)) j p z := by sorry
