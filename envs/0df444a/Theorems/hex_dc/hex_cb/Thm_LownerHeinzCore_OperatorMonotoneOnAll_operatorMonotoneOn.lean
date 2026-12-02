-- Prove2me | Theorems.hex_dc.hex_cb.Thm_LownerHeinzCore_OperatorMonotoneOnAll_operatorMonotoneOn
-- name    : LownerHeinzCore.OperatorMonotoneOnAll.operatorMonotoneOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:05.297163+00:00
-- url     : https://prove2.me/theorems/dccb3651-058c-565f-b418-20e8b8db03b2
-- title:
--   Operator Monotone On All: operator Monotone On
-- statement:
--   Specialize `OperatorMonotoneOnAll` to a single ambient algebra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L399-L403
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Defs.lean#L399-L403

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit 𝓐 [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]

theorem LownerHeinzCore.OperatorMonotoneOnAll.operatorMonotoneOn {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorMonotoneOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorMonotoneOn (𝓐 := 𝓑) s f := by sorry
