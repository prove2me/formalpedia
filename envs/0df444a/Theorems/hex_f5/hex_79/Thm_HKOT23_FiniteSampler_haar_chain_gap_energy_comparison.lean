-- Prove2me | Theorems.hex_f5.hex_79.Thm_HKOT23_FiniteSampler_haar_chain_gap_energy_comparison
-- name    : HKOT23.FiniteSampler.haar_chain_gap_energy_comparison
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:03.198276+00:00
-- url     : https://prove2.me/theorems/f57948cc-6b6f-5b58-af2f-379b10bd53c5
-- title:
--   Haar projector norm gap gives a local energy bound
-- statement:
--   The norm gap of the average of orthogonal local projectors gives a lower bound on the sum of squared residuals away from the global invariant subspace.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open ContinuousLinearMap InnerProductSpace

open Classical in
theorem HKOT23.FiniteSampler.haar_chain_gap_energy_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n : ℕ) (hn : 0 < n) (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (gamma : ℝ)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-gamma)
    (x : E) (hx : P x = 0) :
    (n:ℝ)*gamma*‖x‖^2 ≤ ∑ i, ‖x-Q i x‖^2 := by sorry
