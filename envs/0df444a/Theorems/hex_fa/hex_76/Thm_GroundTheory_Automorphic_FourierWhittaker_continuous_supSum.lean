-- Prove2me | Theorems.hex_fa.hex_76.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_supSum
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_supSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:07:55.519152+00:00
-- url     : https://prove2.me/theorems/fa7676ef-5b32-4b25-bda2-6ad1834791ba
-- title:
--   Fourier Whittaker: continuous sup Sum
-- statement:
--   The Fourier Whittaker construction uses the continuous sup Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L166-L167

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_supSum (m : ℕ) : Continuous (supSum (K := K) (n := n) m) := by sorry
