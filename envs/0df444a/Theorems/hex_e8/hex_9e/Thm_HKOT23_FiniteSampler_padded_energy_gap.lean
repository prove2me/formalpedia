-- Prove2me | Theorems.hex_e8.hex_9e.Thm_HKOT23_FiniteSampler_padded_energy_gap
-- name    : HKOT23.FiniteSampler.padded_energy_gap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:29:27.249954+00:00
-- url     : https://prove2.me/theorems/e89e5585-ba70-5465-9255-0d9f61c3442a
-- title:
--   Explicit contraction for a padded local walk
-- statement:
--   For n local projectors, combine the Haar chain gap with a local squared displacement bound of factor 4R². In an inverse-paired alphabet of size N with at least half the codes idle, the mean contracts the orthogonal complement of the Haar range with gap at least 1/(8NR²·9·2⁴⁵).
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false
open ContinuousLinearMap InnerProductSpace

theorem HKOT23.FiniteSampler.padded_energy_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Type*} [Fintype J] {n N R : ℕ} (hn : 0 < n) (hN : 0 < N) (hR : 0 < R)
    (emb : Fin n × J ↪ Fin N) (V : Fin N → E →ₗᵢ[ℂ] E) (τ : Equiv.Perm (Fin N))
    (hInv : ∀ j x y, inner ℂ (V j x) y = inner ℂ x (V (τ j) y))
    (idle : ∀ j, j ∉ Set.range emb → ∀ x, V j x = x)
    (hHalf : 2*Fintype.card (Fin n × J) ≤ N)
    (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (hP : P.IsSymmetric) (hPP : P*P=P) (hcomp : ‖1-P‖ ≤ 1)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-1/((n:ℝ)*(9*2^45)))
    (hLocal : ∀ i x, ‖x-Q i x‖^2 ≤ 4*(R:ℝ)^2*∑ j : J, ‖V (emb (i,j)) x-x‖^2) :
    let T := (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap
    T*P=P → P*T=P → ‖T-P‖ ≤ 1-(8*(N:ℝ)*R^2*(9*2^45))⁻¹ := by sorry
