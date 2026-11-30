-- Prove2me | Theorems.hex_f3.hex_a2.Thm_GlobalTheory_T_eventually_integralCoords_scalarTensorInclusion
-- name    : GlobalTheory.T.eventually_integralCoords_scalarTensorInclusion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:14.290453+00:00
-- url     : https://prove2.me/theorems/f3a222d4-e660-578d-8692-a28864facb79
-- title:
--   T: eventually integral Coords scalar Tensor Inclusion
-- statement:
--   The T construction uses the eventually integral Coords scalar Tensor Inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralCoordsScalarTensorInclusionStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralCoordsScalarTensorInclusionStatement.lean#L10-L12

import Mathlib
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralCoordsScalarTensorInclusion
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralCoordsScalarTensorInclusionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_integralCoords_scalarTensorInclusion : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (c : G.C), ∀ᶠ w : AwayP p in Filter.cofinite,
    IntC G w (inC G (w.1.adicCompletion ℚ) c) := by sorry
