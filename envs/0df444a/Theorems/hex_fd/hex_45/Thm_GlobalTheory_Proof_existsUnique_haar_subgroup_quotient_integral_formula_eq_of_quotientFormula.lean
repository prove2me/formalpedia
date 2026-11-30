-- Prove2me | Theorems.hex_fd.hex_45.Thm_GlobalTheory_Proof_existsUnique_haar_subgroup_quotient_integral_formula_eq_of_quotientFormula
-- name    : GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.eq_of_quotientFormula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:34.162596+00:00
-- url     : https://prove2.me/theorems/fd4597d1-3df2-4bdb-ace1-ba25373e2783
-- title:
--   exists Unique haar subgroup quotient integral formula: eq of quotient Formula
-- statement:
--   The exists Unique haar subgroup quotient integral formula construction uses the eq of quotient Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L32-L37

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_84.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosetsStatement
import Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarSubgroupQuotientIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)

theorem GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.eq_of_quotientFormula [MeasurableSpace (G ⧸ H)] {dg dg' : Measure G}
    (ν : Measure H) [ν.IsMulLeftInvariant] (μ : Measure (G ⧸ H))
    (h : QuotientFormula H dg ν μ) (h' : QuotientFormula H dg' ν μ) : dg = dg' := by sorry
