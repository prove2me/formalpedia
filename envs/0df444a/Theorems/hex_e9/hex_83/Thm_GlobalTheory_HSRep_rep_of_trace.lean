-- Prove2me | Theorems.hex_e9.hex_83.Thm_GlobalTheory_HSRep_rep_of_trace
-- name    : GlobalTheory.HSRep.rep_of_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:28.662995+00:00
-- url     : https://prove2.me/theorems/e98398b6-4658-5443-a9d4-8269e769c8f9
-- title:
--   HSRep: rep of trace
-- statement:
--   The HSRep construction uses the rep of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsEqSumAevalBoundedIntCoeffAmple.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsEqSumAevalBoundedIntCoeffAmple.lean#L35-L61

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHermSectionValueMulConjAndNormBoundedStatement
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusAmpleSectionIsAffineModelStatement
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientsTranscendenceBasisBasepointFreeStatement
import Definitions.hex_e8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldBasisOfSectionsStatement
import Definitions.hex_88.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBoundStatement
import Definitions.hex_6d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralQuotientRingSectionTupleLocusStatement
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousIntTraceSectionTupleStatement
import Definitions.hex_30.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValuesStatement
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithFunctionFieldCharZeroTrdegStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionsMulMemNormMul
import Definitions.hex_a5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairPowSectionMemAndNormPow
import Definitions.hex_7c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEqSumAevalBoundedIntCoeffAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSRep
open MvPolynomial

theorem GlobalTheory.HSRep.rep_of_trace {K : Type} [Field K] [CharZero K] {D : ℕ} (x : Fin (D + 1) → K) (hx0 : x 0 ≠ 0)
    [FiniteDimensional (ratF x) K] (g : Fin (Module.finrank (ratF x) K) → K) (hg : LinearIndependent (ratF x) g) :
    ∃ w : Fin (Module.finrank (ratF x) K) → K, ∀ (N : ℕ) (f : K)
      (T : Fin (Module.finrank (ratF x) K) → MvPolynomial (Fin (D + 1)) ℤ), (∀ i, (T i).IsHomogeneous N) →
      (∀ i, (Algebra.trace (ratF x) K (f * g i / x 0 ^ N) : K) = aeval (fun l => x l / x 0) (T i)) →
      f = ∑ i, aeval x (T i) * w i := by sorry
