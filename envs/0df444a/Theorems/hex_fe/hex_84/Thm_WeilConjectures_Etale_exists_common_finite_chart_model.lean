-- Prove2me | Theorems.hex_fe.hex_84.Thm_WeilConjectures_Etale_exists_common_finite_chart_model
-- name    : WeilConjectures.Etale.exists_common_finite_chart_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:34.567426+00:00
-- url     : https://prove2.me/theorems/fe849134-cffe-510a-83a2-caee0d2181ac
-- title:
--   Two finite models of an affine chart have a common finite refinement
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra, $X$ Noetherian, and $(j,p)$, $(k,q)$ two finite models over $\operatorname{Spec}B$ of the same map ($j,k$ open immersions, $p,q$ finite, $pj=qk$). There are $T$, an open immersion $i:X\to T$ and finite $a:T\to P$, $b:T\to Q$ with $pa=qb$ locally projective over $K$, and with $(i,j,a)$ and $(i,k,b)$ cartesian squares over $1_X$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10, and Lemma 29.6.8 (tag 0CNG), p. 11; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.exists_common_finite_chart_model {K B : Type} [Field K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] {X P Q : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (j : X ⟶ P) [IsOpenImmersion j] (k : X ⟶ Q) [IsOpenImmersion k]
    (p : P ⟶ Spec (.of B)) [IsFinite p] (q : Q ⟶ Spec (.of B)) [IsFinite q]
    (h : j ≫ p = k ≫ q) :
    ∃ (T : Scheme.{0}) (i : X ⟶ T) (a : T ⟶ P) (b : T ⟶ Q),
      IsOpenImmersion i ∧ IsFinite a ∧ IsFinite b ∧
      a ≫ p = b ≫ q ∧ LocallyProjective K (a ≫ p) ∧
      IsPullback i (𝟙 X) a j ∧ IsPullback i (𝟙 X) b k := by sorry
