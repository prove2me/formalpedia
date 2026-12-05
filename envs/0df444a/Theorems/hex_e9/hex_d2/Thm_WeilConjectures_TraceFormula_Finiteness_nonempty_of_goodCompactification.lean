-- Prove2me | Theorems.hex_e9.hex_d2.Thm_WeilConjectures_TraceFormula_Finiteness_nonempty_of_goodCompactification
-- name    : WeilConjectures.TraceFormula.Finiteness.nonempty_of_goodCompactification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:34.193658+00:00
-- url     : https://prove2.me/theorems/e9d25570-e839-51f8-9599-cb1730c81ee9
-- title:
--   A good compactification yields an elementary fibration
-- statement:
--   Under `NormalizationFiniteHyp`, for radicial data `R` over $A_a$ such that the normalization `XB` of the cover over $\mathbb P^1_{A'}$ is integral and a good compactification, and whose global sections are étale over $A'$, an elementary fibration `ElemFibOfFiniteEtale K A i0 p` exists.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

theorem WeilConjectures.TraceFormula.Finiteness.nonempty_of_goodCompactification (hNF : NormalizationFiniteHyp)
    [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0)
    (R : RadicialData K A a) (hG : GoodCompactification i0 p R.A')
    [AlgebraicGeometry.IsIntegral (XB i0 p R.A')]
    (hΓ : letI := ((Scheme.ΓSpecIso (.of R.A')).inv ≫ (hB i0 p R.A').appTop).hom.toAlgebra
      Algebra.Etale R.A' Γ(XB i0 p R.A', ⊤)) :
    Nonempty (ElemFibOfFiniteEtale K A i0 p) := by sorry
