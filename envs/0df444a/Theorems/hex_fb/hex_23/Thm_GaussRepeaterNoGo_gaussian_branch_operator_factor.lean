-- Prove2me | Theorems.hex_fb.hex_23.Thm_GaussRepeaterNoGo_gaussian_branch_operator_factor
-- name    : GaussRepeaterNoGo.gaussian_branch_operator_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:00:00.627241+00:00
-- url     : https://prove2.me/theorems/fb23094e-e69c-5667-b727-bc7b9288d7a3
-- title:
--   Operator factorization of a Gaussian branch through positive pure loss
-- statement:
--   A Gaussian joint state that is fractionally extendible at strictly positive transmissivity is the exact output of pure loss on the receiver modes of a Gaussian input followed by a receiver channel.
-- source:
--   https://arxiv.org/html/2606.05097v2, Lemma 5 and proof of Theorem 1

import Mathlib
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo
theorem gaussian_branch_operator_factor {N : ℕ} {η : ℝ} (hη : 0 < η)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N η A)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N)))
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (hV : V.transpose = V)
    (d : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)))
    (hCut : FracExt (V.submatrix
      (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))
      (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))) η) :
    ∃ (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      IsTraceClassChannel T ∧ ρ.coefficients = tensorApply T (tensorApply A σ.coefficients) := by sorry
end GaussRepeaterNoGo
