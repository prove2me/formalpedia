-- Prove2me | Theorems.hex_f8.hex_16.Thm_Formalism_L2_S_Pv_SchurTens_memLp_two_of_lintegral
-- name    : Formalism.L2.S.Pv.SchurTens.memLp_two_of_lintegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T06:13:40.358809+00:00
-- url     : https://prove2.me/theorems/f816350f-ba8f-438f-beb6-a8464fe8f91a
-- title:
--   Schur Tens: mem Lp two of lintegral
-- statement:
--   The Schur Tens construction uses the mem Lp two of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/LimitMemLpAndIntegralEq.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/LimitMemLpAndIntegralEq.lean#L19-L26

import Mathlib
import Definitions.hex_d9.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LimitMemLpAndIntegralEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SchurTens
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Formalism.L2.S.Pv.SchurTens.memLp_two_of_lintegral {u : X → ℂ} (hu : AEStronglyMeasurable u μ) (h : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ < ⊤) :
    MemLp u 2 μ := by sorry
