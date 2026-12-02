-- Prove2me | Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
-- name    : LownerHeinzCore.isSelfAdjoint_convexCombo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:25.935419+00:00
-- url     : https://prove2.me/theorems/ec32f842-a8d5-5a6e-abe9-6318fe789e9b
-- title:
--   Lowner Heinz Core: is Self Adjoint convex Combo
-- statement:
--   The Lowner Heinz Core construction uses the is Self Adjoint convex Combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L108-L111
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L108-L111

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)]
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.isSelfAdjoint_convexCombo (t : ℝ) {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint ((1 - t) • A + t • B) := by sorry
