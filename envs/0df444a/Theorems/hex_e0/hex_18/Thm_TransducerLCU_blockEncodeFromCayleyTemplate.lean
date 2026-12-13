-- Prove2me | Theorems.hex_e0.hex_18.Thm_TransducerLCU_blockEncodeFromCayleyTemplate
-- name    : TransducerLCU.blockEncodeFromCayleyTemplate
-- status  : Open
-- author  : @Yuxin
-- created : 2026-12-13T09:30:33.364781+00:00
-- url     : https://prove2.me/theorems/e018f0a8-69ec-5d4b-8cf5-c001eca17b88
-- title:
--   Uniform block encoding from a single-query Cayley transducer
-- statement:
--   Suppose a public gate sandwich around a controlled call to a hidden oracle $Q$ is a transducer of $operatorname{Cay}(Y)$, where $Y$ is Hermitian and $|Y|le
--   ho$ for a public $0<
--   hole1/4$. Given public bounds $Kge1$ for its private resolvent and $wge0$ for its squared catalyst norm, there is a uniform circuit in $Q$ with signal block approximating $Y/(16
--   ho)$ to $O(epsilon)$. Its query count is $O(Kell(1/epsilon)+(1+w)ell(1/epsilon)^2/
--   ho)$, where $ell(x)=max{1,log x}$. The circuit is selected from the template and bounds before $Q$, $Y$ and the catalyst are supplied.
-- source:
--   https://arxiv.org/abs/2609.40073v1, Sections 3.2 and 4.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.blockEncodeFromCayleyTemplate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Sys O : Type) [Fintype Sys] [DecidableEq Sys] [Fintype O] [DecidableEq O]
        (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
        (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
        W₀ ∈ Matrix.unitaryGroup _ ℂ → W₁ ∈ Matrix.unitaryGroup _ ℂ →
        ∀ (K w ρ ε : ℝ), 1 ≤ K → 0 ≤ w → 0 < ρ → ρ ≤ 1 / 4 → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => O) Sys,
          (circ.queryCount : ℝ) ≤ C * (K * ell (1 / ε) + (1 + w) / ρ * ell (1 / ε) ^ 2) ∧
          ∀ (Q : Matrix O O ℂ) (Y : Matrix Sys Sys ℂ) (Γ : Matrix (Fin n) Sys ℂ),
            Q ∈ Matrix.unitaryGroup O ℂ → Yᴴ = Y → ‖Y‖ ≤ ρ →
            let S := W₁ * callOp e false ctrl Q * W₀
            IsTransducer S (cayley Y) Γ → IsUnit (1 - tBlock S) →
            resolventNorm S ≤ K → wComplexity Γ ≤ w →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => Q) 1 0 A' ∧
              ‖A' - ((16 * ρ)⁻¹ : ℂ) • Y‖ ≤ C * ε := by sorry
