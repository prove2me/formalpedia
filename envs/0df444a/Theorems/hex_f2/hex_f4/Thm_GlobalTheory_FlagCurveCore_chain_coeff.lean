-- Prove2me | Theorems.hex_f2.hex_f4.Thm_GlobalTheory_FlagCurveCore_chain_coeff
-- name    : GlobalTheory.FlagCurveCore.chain_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:09:12.865746+00:00
-- url     : https://prove2.me/theorems/f2f4fc65-a132-5ee3-b48e-4f29ebd68171
-- title:
--   Flag Curve Core: chain coeff
-- statement:
--   The Flag Curve Core construction uses the chain coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L106-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L106-L206

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]

theorem GlobalTheory.FlagCurveCore.chain_coeff (blk : σ → β) (pos : σ → ℕ) (hinj : ∀ a b, blk a = blk b → pos a = pos b → a = b)
    (s : Finset σ) :
    coeff (chExp blk pos s) (∏ p ∈ chPairs blk pos s, dif p) = 1 ∧
      ∀ c : β → ℝ, coeff (chExp blk pos s) ((∑ x ∈ s, C (c (blk x)) * X x) * coProd (chPairs blk pos s) dif) =
        ∑ x ∈ s, c (blk x) - ∑ b ∈ s.image blk, c b := by sorry
