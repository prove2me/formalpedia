-- Prove2me | Theorems.hex_ff.hex_26.Thm_GlobalTheory_ShellMass_leviAt_nonneg
-- name    : GlobalTheory.ShellMass.leviAt_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:19:52.037663+00:00
-- url     : https://prove2.me/theorems/ff26b58c-ed07-53b3-9a46-0018ca8d4e4d
-- title:
--   Shell Mass: levi At nonneg
-- statement:
--   The Shell Mass construction uses the levi At nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L96-L98

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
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
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.ShellMass.leviAt_nonneg {P : LocPot X} (hP : IsPsh A P) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) (w : Fin e → ℂ) : 0 ≤ leviAt A P j y w := by sorry
