-- Prove2me | solution 1 for IITTensorNetwork.schmidtRank_pos
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T16:58:46.2505+00:00
-- url     : https://prove2.me/submissions/a7d0369c-dbef-4339-94aa-7a87f43a9cfb

-- Sol generated from Novelty/IITTensorNetworkSchmidt.lean
import Mathlib
import Definitions.hex_19.hex_11.Def_Novelty_IITTensorNetworkEntropy
import Definitions.hex_28.hex_ea.Def_Novelty_IITTensorNetworkSchmidt
import Theorems.hex_ab.hex_0e.Thm_IITTensorNetwork_rank_eq_card_support
import Theorems.hex_56.hex_3d.Thm_IITTensorNetwork_rank_rhoLeft
import Theorems.hex_38.hex_3e.Thm_IITTensorNetwork_sum_eigenvalues_eq_one
import Theorems.hex_ab.hex_53.Thm_IITTensorNetwork_support_nonempty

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



















open IITTensorNetwork in
omit [DecidableEq β] in
theorem solution{M : Matrix α β ℂ} (hM : Normalized M) : 1 ≤ schmidtRank M := by
  have hps := rhoLeft_posSemidef M
  have hsum := sum_eigenvalues_eq_one hps (rhoLeft_trace hM)
  have hne := support_nonempty hsum
  have hrk : (rhoLeft M).rank = (support hps.isHermitian.eigenvalues).card :=
    rank_eq_card_support hps.isHermitian
  rw [rank_rhoLeft] at hrk
  rw [hrk]
  exact Finset.card_pos.mpr hne
