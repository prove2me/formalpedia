-- Prove2me | Theorems.hex_ff.hex_8a.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_of_isNilpotent
-- name    : GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:41.755904+00:00
-- url     : https://prove2.me/theorems/ff8a837d-b141-4509-87d0-6ab722b1c960
-- title:
--   Trace Spec: trace aeval of is Nilpotent
-- statement:
--   The Trace Spec construction uses the trace aeval of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L14-L28

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map
import Theorems.hex_df.hex_1f.Thm_GlobalTheory_TraceAeval_trace_aeval_of_isNilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
variable {C : Type*} [Field C] [IsAlgClosed C]

theorem GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_of_isNilpotent {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
    (g : Module.End C V) (μ : C) (h : IsNilpotent (g - algebraMap C _ μ)) (p : C[X]) :
    LinearMap.trace C V (aeval g p) = (finrank C V : C) * p.eval μ := by sorry
