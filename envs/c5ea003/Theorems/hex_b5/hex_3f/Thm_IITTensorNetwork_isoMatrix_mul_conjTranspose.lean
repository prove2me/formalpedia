-- Prove2me | Theorems.hex_b5.hex_3f.Thm_IITTensorNetwork_isoMatrix_mul_conjTranspose
-- name    : IITTensorNetwork.isoMatrix_mul_conjTranspose
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T16:06:24.276509+00:00
-- url     : https://prove2.me/theorems/b53fb99b-c276-4d24-9967-ddab2db6cf2b
-- title:
--   IsoMatrix mul conjTranspose
-- statement:
--   Formal statement of `IITTensorNetwork.isoMatrix_mul_conjTranspose` from the Aether Catalog (Novelty). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem IITTensorNetwork.isoMatrix_mul_conjTranspose(hu : Function.Injective u) :
--       isoMatrix u * (isoMatrix u)ᴴ
--         = Matrix.diagonal (fun f => if f ∈ Finset.image u Finset.univ then (1 : ℂ) else 0) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/IITTensorNetworkSchmidt.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/IITTensorNetworkSchmidt.lean#L223

-- Thm stub generated from Novelty/IITTensorNetworkSchmidt.lean
import Mathlib
import Definitions.hex_19.hex_11.Def_Novelty_IITTensorNetworkEntropy
import Definitions.hex_28.hex_ea.Def_Novelty_IITTensorNetworkSchmidt

/-! # Bipartite pure states, Schmidt rank and quantum mutual information

A pure state of a bipartite quantum system `A ⊗ B` with finite local index sets
`α` and `β` is encoded by its coefficient matrix `M : Matrix α β ℂ`, normalized
by `∑ i j, ‖M i j‖ ^ 2 = 1`.  The two reduced density matrices are `M * Mᴴ`
(on `A`) and `Mᴴ * M` (on `B`), the *Schmidt rank* across the cut is the rank of
`M`, and, since the global state is pure, the quantum mutual information across
the cut is

`I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ_AB) = S(ρ_A) + S(ρ_B)`.

Main results:

* `rhoLeft_trace`, `rhoRight_trace` : the reduced matrices are density matrices;
* `schmidtRank_pos` : the Schmidt rank of a normalized state is at least one;
* `mutualInformation_nonneg`;
* `mutualInformation_le_two_log_schmidtRank` : the mutual information across a
  cut is at most `2 log (Schmidt rank)`;
* `mutualInformation_eq_zero_iff_schmidtRank_eq_one` : the mutual information
  vanishes exactly for product states across the cut;
* `vnEntropy_rhoLeft_eq_rhoRight` : the two marginal entropies of a pure state
  agree (equal-dimension parts), so `I(A : B) = 2 S(ρ_A)`;
* `mutualInformation_flat` : a flat Schmidt spectrum of rank `r` gives
  `I(A : B) = 2 log r`, the maximum allowed by the Schmidt rank.
-/

open Finset Matrix
open scoped ComplexOrder

open IITTensorNetwork


variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]





















variable {α : Type*} [Fintype α] [DecidableEq α]





variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {u : γ → α} {v : γ → β}





omit [Fintype α] [DecidableEq γ] in

theorem IITTensorNetwork.isoMatrix_mul_conjTranspose(hu : Function.Injective u) :
    isoMatrix u * (isoMatrix u)ᴴ
      = Matrix.diagonal (fun f => if f ∈ Finset.image u Finset.univ then (1 : ℂ) else 0) := by sorry
