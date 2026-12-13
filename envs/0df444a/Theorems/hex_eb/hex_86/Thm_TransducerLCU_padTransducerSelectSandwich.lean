-- Prove2me | Theorems.hex_eb.hex_86.Thm_TransducerLCU_padTransducerSelectSandwich
-- name    : TransducerLCU.padTransducerSelectSandwich
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T12:57:06.41862+00:00
-- url     : https://prove2.me/theorems/eb86d9fb-e5f9-5f1b-b09a-905a261df011
-- title:
--   Register padding for a one-query transducer
-- statement:
--   Suppose a transducer is implemented by two fixed gates around one call that acts as the oracle on disjoint spectator copies and as identity on an auxiliary summand. After padding the auxiliary summand, the transducer can be realized by a single controlled call in the usual tensor-register model with the same public action and a finite private register. The catalyst norm does not increase. The private resolvent remains invertible and its norm is at most the maximum of the old bound and $1/2$. This statement includes the case where the oracle index is empty and the auxiliary summand is empty.
-- source:
--   Auxiliary construction for arXiv:2609.40073v1, Sec. 4.1 and Assumption 2.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.padTransducerSelectSandwich
    (Sys Priv Aux Active O Spect : Type)
    [Fintype Sys] [DecidableEq Sys] [Fintype Priv] [DecidableEq Priv]
    [Fintype Aux] [DecidableEq Aux] [Fintype Active] [DecidableEq Active]
    [Fintype O] [DecidableEq O] [Fintype Spect] [DecidableEq Spect]
    (layout : Aux ⊕ Active ≃ Sys ⊕ Priv) (slots : Active ≃ O × Spect)
    (hO : Nonempty O ∨ IsEmpty Aux)
    (G₀ G₁ : Matrix (Aux ⊕ Active) (Aux ⊕ Active) ℂ)
    (hG₀ : G₀ ∈ Matrix.unitaryGroup _ ℂ) (hG₁ : G₁ ∈ Matrix.unitaryGroup _ ℂ) :
    ∃ (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
      (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ (Q : Matrix O O ℂ) (V : Matrix Sys Sys ℂ) (Γ : Matrix Priv Sys ℂ),
        let S := Matrix.reindex layout layout
          (G₁ * Matrix.fromBlocks 1 0 0 (callOp slots false (fun _ => true) Q) * G₀)
        let S' := W₁ * callOp e false ctrl Q * W₀
        IsTransducer S V Γ → IsUnit (1 - tBlock S) →
        ∃ Γ', IsTransducer S' V Γ' ∧ IsUnit (1 - tBlock S') ∧
          resolventNorm S' ≤ max (resolventNorm S) (1 / 2) ∧
          wComplexity Γ' ≤ wComplexity Γ := by sorry
