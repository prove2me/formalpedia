-- Prove2me | Theorems.hex_dd.hex_89.Thm_GlobalTheory_CompanionTheory_TraceJac_trace_radical
-- name    : GlobalTheory.CompanionTheory.TraceJac.trace_radical
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:17.021022+00:00
-- url     : https://prove2.me/theorems/dd89cc95-e4ed-4a20-b8ef-98be24afb8ff
-- title:
--   Trace Jac: trace radical
-- statement:
--   The Trace Jac construction uses the trace radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L24-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L24-L67

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
include F

theorem GlobalTheory.CompanionTheory.TraceJac.trace_radical (π : R) (hπ : Irreducible π) (y z : integralClosure R L) (n : ℕ)
    (h : y ^ n = algebraMap R _ π * z) :
    ∃ r : R, algebraMap R F (π * r) = Algebra.trace F L (y : L) := by sorry
