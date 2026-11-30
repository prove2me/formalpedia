-- Prove2me | Theorems.hex_50.hex_93.Thm_ShorIrreducible_not_hasBondDim_shorState_pow
-- name    : ShorIrreducible.not_hasBondDim_shorState_pow
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T16:13:59.278397+00:00
-- url     : https://prove2.me/theorems/50933d99-0c89-499d-aabf-7c6ae36b80a3
-- title:
--   No sub-`r` bond dimension for the modular-exponentiation state.
-- statement:
--   **No sub-`r` bond dimension for the modular-exponentiation state.**
--
--   ```lean
--   theorem ShorIrreducible.not_hasBondDim_shorState_pow{a : G} {r m : ℕ} (hr : orderOf a = r) (hrpos : 0 < r)
--       (hm : 0 < m) {χ : ℕ} (hχ : χ < r) :
--       ¬ HasBondDim (shorState (r * m) (powFun a (r * m))) χ := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ShorFullState.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ShorFullState.lean#L285

-- Thm stub generated from Novelty/ShorFullState.lean
import Mathlib
import Definitions.hex_28.hex_5f.Def_Novelty_IITTensorNetworkMPS
import Definitions.hex_46.hex_a5.Def_Novelty_ShorFullState
import Definitions.hex_4e.hex_75.Def_Novelty_ShorMatchRank

/-! # The full Shor state is exponentially entangled: Schmidt rank exactly `r`

The state produced by the modular-exponentiation stage of Shor's algorithm is

`|ψ⟩ = Q^{-1/2} ∑_{x < Q} |x⟩ |a^x mod N⟩`,

with `Q` the size of the exponent register and `r = ord_N(a)`.  This file
computes *exactly* the entanglement data of `|ψ⟩` across the register cut,
under the only structural hypothesis that matters:

`HasExactPeriod r F : F x = F y ↔ x ≡ y (mod r)`,

which holds for `F x = a^x` with `r = orderOf a` (`hasExactPeriod_powFun`).

Main results (for `Q = r * m`, `0 < r`, `0 < m`):

* `schmidtRank_shorState` : the Schmidt rank across the cut is **exactly `r`**;
* `normalized_shorState` : the state is a unit vector;
* `entanglementEntropy_shorState` : `S = log r` — the maximum compatible with
  the rank, i.e. the Schmidt spectrum is *flat* (`flatSchmidtSpectrum_shorState`);
* `mutualInformation_shorState` : `I(A:B) = 2 log r`;
* `bondDim_shorState_ge` / `not_hasBondDim_shorState` : every MPS / tensor-train
  representation across the cut needs bond dimension `≥ r`, so no
  `poly(log N)`-bond-dimension emulation of the state exists unless `r` is
  itself polynomially small.

The last item is the precise obstruction to the "tensor-train QFT emulation"
proposal: its low-rank precondition already fails at the *input* of the QFT.
-/

open Finset Matrix
open scoped ComplexOrder

open ShorIrreducible

open IITTensorNetwork


variable {β : Type*} [Fintype β] [DecidableEq β]



variable {Q r : ℕ} {F : Fin Q → β}




/-! ## The Shor register state -/


variable {β : Type*} [Fintype β] [DecidableEq β]





variable {r m : ℕ} {F : Fin (r * m) → β}









/-! ## The concrete modular-exponentiation state -/


variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem ShorIrreducible.not_hasBondDim_shorState_pow{a : G} {r m : ℕ} (hr : orderOf a = r) (hrpos : 0 < r)
    (hm : 0 < m) {χ : ℕ} (hχ : χ < r) :
    ¬ HasBondDim (shorState (r * m) (powFun a (r * m))) χ := by sorry
