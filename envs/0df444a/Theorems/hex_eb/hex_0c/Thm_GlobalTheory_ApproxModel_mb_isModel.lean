-- Prove2me | Theorems.hex_eb.hex_0c.Thm_GlobalTheory_ApproxModel_mb_isModel
-- name    : GlobalTheory.ApproxModel.mb_isModel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:37:38.932894+00:00
-- url     : https://prove2.me/theorems/eb0cc974-eecc-53b1-8257-97a8ccfa4d79
-- title:
--   Approx Model: mb is Model
-- statement:
--   The Approx Model construction uses the mb is Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbIsModel.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbIsModel.lean#L35-L58

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedAdelicMetricIdentityStatement
import Definitions.hex_ad.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedOfPositiveNorms
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetricsStatement
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConjugateInvariantWeightStatement
import Definitions.hex_cc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightConjugationCompatibilityStatement
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbIsModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ApproxModel

theorem GlobalTheory.ApproxModel.mb_isModel : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y), O.Reads A T H →
  ∀ (B : ℝ), 2 ≤ B → ∀ (u : Wt O.Y) (s : ℚ), IsRat O.Y u → 0 < s → WeightThresholdDefs.Dominant O.Y (A.sh u s) →
  O.Y.semipos (O.Y.Mbar B u s) → ∀ c : O.s.Comp, (O.Mb B u s c).IsModel := by sorry
