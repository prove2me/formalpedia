-- Prove2me | Theorems.hex_e7.hex_b5.Thm_GaussRepeaterNoGo_repeater_conditioned_probe_fractionally_extendible
-- name    : GaussRepeaterNoGo.repeater_conditioned_probe_fractionally_extendible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T11:43:17.891589+00:00
-- url     : https://prove2.me/theorems/e7b5e783-e1ee-5433-b64d-cc7dc72d367b
-- title:
--   Fractional extendibility of each Gaussian repeater probe branch
-- statement:
--   For a Gaussian state on the input of a Gaussian repeater and a reference, the normalized conditional output is fractionally extendible on the receiver side with parameter equal to the product of the segment transmissivities. This holds for almost every full homodyne record and for every fixed Gaussian joint probe.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof, conditioned Gaussian operations on the squeezed probe

import Mathlib
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_e8.hex_a2.Def_GaussRepeaterNoGo_GaussOpQCM

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo

theorem repeater_conditioned_probe_fractionally_extendible {N s K : ℕ} (γ : Fin (s + 2) → ℝ)
    (hγ : ∀ l, 0 ≤ γ l ∧ γ l ≤ 1)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N)))
    (V : Matrix ((Fin N ⊕ Fin N) × Fin 2) ((Fin N ⊕ Fin N) × Fin 2) ℝ) (hV : V.transpose = V)
    (d : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x, ∃ (p : ℝ) (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (W : Matrix ((Fin N ⊕ Fin N) × Fin 2) ((Fin N ⊕ Fin N) × Fin 2) ℝ)
      (m : (Fin N ⊕ Fin N) × Fin 2 → ℝ),
      0 < p ∧ W.transpose = W ∧ tensorApply (R x) ρ.coefficients = (p : ℂ) • σ.coefficients ∧
      FracExt (W.submatrix
         (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))
         (fun a : (Fin N ⊕ Fin N) × Fin 2 => (Equiv.sumComm (Fin N) (Fin N) a.1,a.2))) (∏ l, γ l) ∧
      ∀ ξ, oscillatorCharacteristic
        (σ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
          (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
        Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (W *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((m ⬝ᵥ ξ : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
