-- Prove2me | Theorems.hex_e0.hex_b2.Thm_GroundTheory_Automorphic_FourierWhittaker_extGe_lowSplit
-- name    : GroundTheory.Automorphic.FourierWhittaker.extGe_lowSplit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:08:31.058135+00:00
-- url     : https://prove2.me/theorems/e0b2e88e-dce4-4ffc-9e73-c349d93aa19c
-- title:
--   Fourier Whittaker: ext Ge low Split
-- statement:
--   The Fourier Whittaker construction uses the ext Ge low Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L278-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L278-L294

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

theorem GroundTheory.Automorphic.FourierWhittaker.extGe_lowSplit {R : Type*} [AddCommGroup R] (k : ℕ) (B : LowPos n k → R)
    (A : AutomorphicForm.UPos n k → R) :
    extGe (fun i => Sum.elim B A (lowSplit k i)) = extLow B + extU A := by sorry
