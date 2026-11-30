-- Prove2me | Theorems.hex_bc.hex_8a.Thm_IITTensorNetwork_phi_bellPair
-- name    : IITTensorNetwork.phi_bellPair
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T10:25:56.653005+00:00
-- url     : https://prove2.me/theorems/bc8a5a7a-b69e-4b07-a446-44fe936d31b5
-- title:
--   The bound is attained at the Bell state.
-- statement:
--   **The bound is attained at the Bell state.**  For `c = s = 1/√2` the
--   integrated information is exactly `2 log 2 = 2 log (Schmidt rank)`.
--
--   ```lean
--   theorem IITTensorNetwork.phi_bellPair:
--       Phi (qubitPairState_normalized (c := (Real.sqrt 2)⁻¹) (s := (Real.sqrt 2)⁻¹)
--         (by rw [← two_mul]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num)) (le_refl 2)
--         = 2 * Real.log 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/IITTensorNetworkSchmidtSpectrum.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/IITTensorNetworkSchmidtSpectrum.lean#L240

-- Thm stub generated from Novelty/IITTensorNetworkSchmidtSpectrum.lean
import Mathlib
import Definitions.hex_ef.hex_4b.Def_Novelty_IITTensorNetworkEquality
import Definitions.hex_11.hex_ba.Def_Novelty_IITTensorNetworkPhi
import Definitions.hex_14.hex_2b.Def_Novelty_IITTensorNetworkSchmidtSpectrum
import Theorems.hex_82.hex_63.Thm_IITTensorNetwork_qubitPairState_normalized

/-! # Schmidt-diagonal states and the failure of "Φ = 2 log (Schmidt rank)"

The mission conjecture in its naive reading — that the integrated information of
a tensor network state is determined by its Schmidt rank — is *false*: the
mutual information across a cut depends on the whole Schmidt spectrum, not just
on the number of nonzero Schmidt coefficients.  The Schmidt rank only provides
the upper bound `2 log (Schmidt rank)` proved in the companion files, and the
bound is attained exactly at a flat spectrum (`IITTensorNetworkEquality`).

This file provides the explicit witness.  We work with states given in Schmidt
form: a real vector `v` of Schmidt coefficients yields the coefficient matrix
`schmidtDiag v = diagonal v`, for which everything is computable:

* `normalized_schmidtDiag_iff` : normalization is `∑ v i ^ 2 = 1`;
* `mutualInformation_schmidtDiag` : `I = 2 ∑ -v i² log (v i²)`;
* `schmidtRank_schmidtDiag` : the Schmidt rank is the number of nonzero
  coefficients;
* `mutualInformation_schmidtDiag_lt_of_not_flat` /
  `mutualInformation_schmidtDiag_of_flat` : the sharp dichotomy against the
  bound `2 log (card)`.

We then instantiate this with a one-parameter family of two-qubit states
`qubitPairState c s = c|00⟩ + s|11⟩` (a matrix product state of bond dimension
two) and prove:

* `phi_qubitPair` : `Φ = 2(-c² log c² - s² log s²)`;
* `schmidtRank_qubitPair` : the Schmidt rank is `2` whenever `c, s ≠ 0`;
* `phi_qubitPair_lt_two_log_two` : as soon as `c² ≠ 1/2` the integrated
  information is *strictly* below `2 log 2 = 2 log (Schmidt rank)`, so `Φ` is
  not a function of the Schmidt rank;
* `phi_bellPair` : at `c = s = 1/√2` the value `2 log 2` is attained, so the
  bound is sharp — the bond-dimension-two cap `Φ ≤ 2 log 2` of
  `mutualInformation_mps_bondDim_two_le` is exactly the Bell/GHZ value.
-/

open Finset Matrix
open scoped ComplexOrder

open IITTensorNetwork

/-! ## States in Schmidt-diagonal form -/


variable {α : Type*} [Fintype α] [DecidableEq α]











/-! ## Integrated information of a two-site chain -/


variable {d : ℕ} {psi : (Fin 2 → Fin d) → ℂ}



/-! ## The two-qubit family `c|00⟩ + s|11⟩` -/

theorem IITTensorNetwork.phi_bellPair:
    Phi (qubitPairState_normalized (c := (Real.sqrt 2)⁻¹) (s := (Real.sqrt 2)⁻¹)
      (by rw [← two_mul]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num)) (le_refl 2)
      = 2 * Real.log 2 := by sorry
