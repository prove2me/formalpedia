-- Prove2me | Theorems.hex_df.hex_2c.Thm_GlobalTheory_CharpolyCont_continuous_charpoly_coeff_mulLeft
-- name    : GlobalTheory.CharpolyCont.continuous_charpoly_coeff_mulLeft
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:20.813118+00:00
-- url     : https://prove2.me/theorems/df2ce22c-f8a6-5204-a875-7b95344b9474
-- title:
--   Charpoly Cont: continuous charpoly coeff mul Left
-- statement:
--   The Charpoly Cont construction uses the continuous charpoly coeff mul Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP.lean#L18-L37

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_4c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CharpolyCont

theorem GlobalTheory.CharpolyCont.continuous_charpoly_coeff_mulLeft {R A : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A] [TopologicalSpace A] [IsModuleTopology R A]
    (k : ℕ) : Continuous fun a : A => (LinearMap.charpoly (LinearMap.mulLeft R a)).coeff k := by sorry
