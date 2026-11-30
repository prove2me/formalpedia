-- Prove2me | Theorems.hex_5a.hex_a5.Thm_IITTensorNetwork_schmidtRank_le_of_hasBondDim
-- name    : IITTensorNetwork.schmidtRank_le_of_hasBondDim
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T16:02:25.516748+00:00
-- url     : https://prove2.me/theorems/5aa53277-119d-4aff-bf1c-6163f4be7440
-- title:
--   Bond dimension bounds the Schmidt rank.
-- statement:
--   **Bond dimension bounds the Schmidt rank.**
--
--   ```lean
--   theorem IITTensorNetwork.schmidtRank_le_of_hasBondDim{M : Matrix α β ℂ} {χ : ℕ} (h : HasBondDim M χ) :
--       schmidtRank M ≤ χ := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/IITTensorNetworkMPS.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/IITTensorNetworkMPS.lean#L34

-- Thm stub generated from Novelty/IITTensorNetworkMPS.lean
import Mathlib
import Definitions.hex_28.hex_5f.Def_Novelty_IITTensorNetworkMPS
import Definitions.hex_28.hex_ea.Def_Novelty_IITTensorNetworkSchmidt

/-! # Bond dimension of matrix product states and the Schmidt rank bound

A tensor network state has *bond dimension at most `χ`* across a cut when its
coefficient matrix factors through a `χ`-dimensional auxiliary (virtual) space.
This is exactly the structure of a matrix product state (MPS) cut open at one
bond.  We prove:

* `schmidtRank_le_of_hasBondDim` : bond dimension bounds the Schmidt rank;
* `mutualInformation_le_two_log_bondDim` : hence the quantum mutual information
  across the cut is at most `2 log χ`;
* `mpsCutMatrix_factorization` and `hasBondDim_mpsCutMatrix` : an explicit MPS
  built from local tensors of bond dimension `χ` has bond dimension `χ`;
* `mutualInformation_mps_bondDim_two_le` : for bond dimension `2`, the mutual
  information across the cut is at most `2 log 2 = log 4`, the value attained by
  a maximally entangled qubit pair.
-/

open Finset Matrix
open scoped ComplexOrder

open IITTensorNetwork


variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]


omit [Fintype α] [DecidableEq α] [DecidableEq β] in

theorem IITTensorNetwork.schmidtRank_le_of_hasBondDim{M : Matrix α β ℂ} {χ : ℕ} (h : HasBondDim M χ) :
    schmidtRank M ≤ χ := by sorry
