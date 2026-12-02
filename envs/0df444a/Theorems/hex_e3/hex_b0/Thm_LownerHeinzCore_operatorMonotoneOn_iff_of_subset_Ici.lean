-- Prove2me | Theorems.hex_e3.hex_b0.Thm_LownerHeinzCore_operatorMonotoneOn_iff_of_subset_Ici
-- name    : LownerHeinzCore.operatorMonotoneOn_iff_of_subset_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:26.809478+00:00
-- url     : https://prove2.me/theorems/e3b093a3-ffd1-5d86-9632-bd35e6624ad7
-- title:
--   Lowner Heinz Core: operator Monotone On iff of subset Ici
-- statement:
--   On a set `s ⊆ [0, ∞)` the self-adjointness hypotheses in `OperatorMonotoneOn` are
--   equivalent to the previous nonnegativity-based formulation, since for self-adjoint elements
--   `spectrum ℝ A ⊆ s ⊆ [0, ∞)` already forces `0 ≤ A`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L346-L356
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L346-L356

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
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorMonotoneOn_iff_of_subset_Ici {s : Set ℝ} (hs : s ⊆ Set.Ici (0 : ℝ))
    (f : ℝ → ℝ) :
    OperatorMonotoneOn (𝓐 := 𝓐) s f ↔
      ∀ ⦃A B : 𝓐⦄, 0 ≤ A → 0 ≤ B → B ≤ A →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → cfcR f B ≤ cfcR f A := by sorry
