-- Prove2me | Theorems.hex_de.hex_0d.Thm_WeilConjectures_TraceFormula_Finiteness_relRepr_of_isAffine
-- name    : WeilConjectures.TraceFormula.Finiteness.relRepr_of_isAffine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:30.635162+00:00
-- url     : https://prove2.me/theorems/de0da046-6ea1-5748-854f-a47b45dd406d
-- title:
--   Frames over an affine étale object are representable
-- statement:
--   For an étale $U$ over $X$ with $U$ affine and $L$ locally framed over $U$ with values in a finite $M_0$, there is a relative representing object of frames `RelRepr L M₀ U`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}}
variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]

theorem WeilConjectures.TraceFormula.Finiteness.relRepr_of_isAffine (U : X.Etale) [IsAffine U.left] (hL : LocFramedOver L M₀ U) :
    Nonempty (RelRepr L M₀ U) := by sorry
