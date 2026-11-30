-- Prove2me | Theorems.hex_e3.hex_c2.Thm_GlobalTheory_Harm_span_range_coordProd
-- name    : GlobalTheory.Harm.span_range_coordProd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:42.532559+00:00
-- url     : https://prove2.me/theorems/e3c25a20-82c9-46a0-aab3-8b5cf90626d6
-- title:
--   Harm: span range coord Prod
-- statement:
--   The Harm construction uses the span range coord Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SpanGridPerpVecEqOrbitSpanOfLe.lean#L167-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SpanGridPerpVecEqOrbitSpanOfLe.lean#L167-L195

import Mathlib
import Definitions.hex_7c.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_PerpVecPerpSt
import Definitions.hex_7f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_FormPartialDerivatives
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfEvalGridEqZeroOfTotalDegreeLe
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.TB (perpVec hMat)
open ReciprocityTheory.ChartRestriction.G.FD (cc)
open GlobalTheory GlobalTheory.Harm
variable {R S : Type} [CommRing R] [CommRing S] {T : Type*} [Fintype T] {ι : Type} [Fintype ι]
  {p q n : ℕ}
variable {K : Type} [Field K]

theorem GlobalTheory.Harm.span_range_coordProd (hpq : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (w w' : T → ι → Fin n → K)
    (hw : ∀ y y' : T → Fin n → K, ∃ x : ι → K,
      (∀ t k, ∑ i, x i * w t i k = y t k) ∧ ∀ t k, ∑ i, x i * w' t i k = y' t k) :
    Submodule.span K (Set.range (coordProd c c' w w')) = orbitSpan K hpq c c' := by sorry
