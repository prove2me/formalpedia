-- Prove2me | Theorems.hex_f9.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isPrime_of_forms
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.isPrime_of_forms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:12.054115+00:00
-- url     : https://prove2.me/theorems/f924d48a-1423-452f-8a68-7058627622a7
-- title:
--   I1: is Prime of forms
-- statement:
--   The I1 construction uses the is Prime of forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L191-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L191-L202

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.isPrime_of_forms {P : Ideal (MRingOver F ι)}
    (hP : P.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) (hne : P ≠ ⊤)
    (h : ∀ (x y : MRingOver F ι) (a b : K → ℕ), x ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) a →
      y ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) b → x * y ∈ P → x ∈ P ∨ y ∈ P) :
    P.IsPrime := by sorry
