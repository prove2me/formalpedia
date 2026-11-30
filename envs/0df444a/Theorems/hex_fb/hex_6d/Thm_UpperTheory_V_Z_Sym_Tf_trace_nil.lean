-- Prove2me | Theorems.hex_fb.hex_6d.Thm_UpperTheory_V_Z_Sym_Tf_trace_nil
-- name    : UpperTheory.V.Z.Sym.Tf.trace_nil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:27:05.836568+00:00
-- url     : https://prove2.me/theorems/fb6daa43-0acc-521b-b6ff-2ade7bf157e9
-- title:
--   Tf: trace nil
-- statement:
--   The Tf construction uses the trace nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L61-L65

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem UpperTheory.V.Z.Sym.Tf.trace_nil (n : Λ → End ℂ M) (Θ : End ℂ M) (σ : Λ → Λ) (hc : ∀ a b, Commute (n a) (n b)) (hn : ∀ a, IsNilpotent (n a))
    (h : ∀ a, Θ * n a = n (σ a) * Θ) (a : Λ) : LinearMap.trace ℂ M (n a * Θ) = 0 := by sorry
