-- Prove2me | Theorems.hex_e6.hex_08.Thm_WeilConjectures_TraceFormula_Glue_isZero_fiber_higherDirectImage
-- name    : WeilConjectures.TraceFormula.Glue.isZero_fiber_higherDirectImage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:06:07.258526+00:00
-- url     : https://prove2.me/theorems/e6080d47-3bac-5bfe-93ce-52c443102bb1
-- title:
--   Higher direct images vanish over a closed subset
-- statement:
--   Let $k$ be perfect, $g:X\to Y$ locally projective over $k$, $i_Z:Z\to Y$ closed and $G$ an abelian étale sheaf on $X$ which is torsion with zero stalks over $g^{-1}(Z)$. Then for every $q$ and every separably closed geometric point $z$ of $Z$, the stalk of $R^qg_*G$ at $i_Z\circ z$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)
variable {g iZ}

theorem WeilConjectures.TraceFormula.Glue.isZero_fiber_higherDirectImage {k : Type} [Field k] [PerfectField k]
    (hg : LocallyProjective k g) {G : SmallEtaleAbelianSheaf X} (hG : VanishOver g iZ G) (q : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    IsZero ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber (A := Ab.{1}).obj
      ((higherDirectImage g q).obj G)) := by sorry
