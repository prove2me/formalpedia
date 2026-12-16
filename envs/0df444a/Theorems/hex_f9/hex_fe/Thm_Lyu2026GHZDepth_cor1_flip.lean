-- Prove2me | Theorems.hex_f9.hex_fe.Thm_Lyu2026GHZDepth_cor1_flip
-- name    : Lyu2026GHZDepth.cor1_flip
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:23.349045+00:00
-- url     : https://prove2.me/theorems/f9fef3d5-9b7f-5e64-a452-5129499f60ac
-- title:
--   Corollary 1: flip-symmetric X states, |c| <= L_k
-- statement:
--   If moreover sigma(z,z) = sigma(zbar,zbar) for all z, then sigma is k-producible exactly when |sigma(0^N,1^N)| <= L_k = inf over k-coverings y of sum_A sigma(z_A,z_A) y_A.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Corollary 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

open ComplexOrder in
theorem cor1_flip {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    (hflip : ∀ z, σ (flipStr z) (flipStr z) = σ z z) :
    IsKProducible k σ ↔
      ‖σ (zeroStr N) (oneStr N)‖ ≤
        sInf ((fun y => ∑ A ∈ cutReps N, (σ (cutStr A) (cutStr A)).re * y A) ''
          {y | IsCovering N k y}) := by
  sorry

end Lyu2026GHZDepth
