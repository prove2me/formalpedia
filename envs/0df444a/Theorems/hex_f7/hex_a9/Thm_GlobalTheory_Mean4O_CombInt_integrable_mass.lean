-- Prove2me | Theorems.hex_f7.hex_a9.Thm_GlobalTheory_Mean4O_CombInt_integrable_mass
-- name    : GlobalTheory.Mean4O.CombInt.integrable_mass
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:45:42.488217+00:00
-- url     : https://prove2.me/theorems/f7a97a83-305b-5507-8586-89725ed0eda4
-- title:
--   Comb Int: integrable mass
-- statement:
--   The Comb Int construction uses the integrable mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralContinuityEstimate.lean#L98-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralContinuityEstimate.lean#L98-L117

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombInt
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {Z : Set X} {r : X → ℝ} {Om : LocPot X}

theorem GlobalTheory.Mean4O.CombInt.integrable_mass [CompactSpace X] [T2Space X] (hb : IsBd A Z r Om) (Q : ChartPartition A)
    {T : Fin e → LocPot X} (hT : MIntegrable A T (cut Z Set.univ fun x => Real.log (r x))) (j : Fin A.n) :
    IntegrableOn (fun y => Q.χ j ((A.chart j).symm y) * cut Z Set.univ (fun _ => 1) ((A.chart j).symm y) *
      locDens A T j y) (A.chart j).target := by sorry
