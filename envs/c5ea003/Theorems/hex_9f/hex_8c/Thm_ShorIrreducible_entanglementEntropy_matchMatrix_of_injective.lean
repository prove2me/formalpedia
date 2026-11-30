-- Prove2me | Theorems.hex_9f.hex_8c.Thm_ShorIrreducible_entanglementEntropy_matchMatrix_of_injective
-- name    : ShorIrreducible.entanglementEntropy_matchMatrix_of_injective
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T16:10:14.556241+00:00
-- url     : https://prove2.me/theorems/9f8c9d81-fd75-4835-b624-9adc4ca3e327
-- title:
--   **A fibre-matching state with injective labellings has a flat Schmidt
-- statement:
--   **A fibre-matching state with injective labellings has a flat Schmidt
--   spectrum.**  This is the regime in which every nonzero amplitude of the state is
--   the *same*: there is no decaying singular-value tail whatsoever, so no
--   truncation of the bond dimension can be accurate.
--
--   ```lean
--   theorem ShorIrreducible.entanglementEntropy_matchMatrix_of_injective(hu : Function.Injective u)
--       (hv : Function.Injective v)
--       (hnorm : c ^ 2 * ((matchSet u v).card : ℝ) = 1) (hne : (matchSet u v).Nonempty) :
--       entanglementEntropy (matchMatrix u v c) = Real.log ((matchSet u v).card) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ShorMatchRank.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ShorMatchRank.lean#L318

-- Thm stub generated from Novelty/ShorMatchRank.lean
import Mathlib
import Definitions.hex_28.hex_ea.Def_Novelty_IITTensorNetworkSchmidt
import Definitions.hex_7e.hex_b3.Def_Novelty_IITTensorNetworkWeightedGHZ
import Definitions.hex_4e.hex_75.Def_Novelty_ShorMatchRank

/-! # Fibre-matching bipartite states: exact Schmidt data

This file develops the linear-algebra engine used in the assessment of the
"de-quantization of Shor" proposal (`ShorCombState`, `ShorFullState`,
`ShorQFTOutput`).

A great many states produced by a *classical reversible computation run in
superposition* have the following shape.  Two finite index sets `α` (left
register) and `β` (right register) are equipped with maps
`u : α → σ` and `v : β → σ` into a common set of *labels*, and the amplitude of
`|f⟩|g⟩` is a constant `c` when the labels match and `0` otherwise:

`M f g = if u f = v g then c else 0`.

For Shor's algorithm: `α` is the exponent register, `β` the function register,
`σ = ZMod r` records the exponent modulo the multiplicative order `r`, `u` is
reduction mod `r` and `v` is the discrete logarithm.  For the *comb* (the state
of the exponent register after the function register is measured), `α`, `β` are
the two halves of the exponent register and `σ = ZMod r` again.

We prove that such a state is *exactly* in Schmidt form with

* Schmidt rank  = `#(image u ∩ image v)`  (`schmidtRank_matchMatrix`),
* Schmidt coefficients `w s = c √(|u⁻¹ s| · |v⁻¹ s|)`,

so all entanglement quantities of the state are computed in closed form:
`entanglementEntropy_matchMatrix`, `mutualInformation_matchMatrix`, and in the
balanced ("all fibres of equal size") case the spectrum is *flat*, saturating
every Schmidt-rank bound: `entanglementEntropy_matchMatrix_of_balanced`,
`flatSchmidtSpectrum_matchMatrix_of_balanced`.

The negative consequence for tensor-network emulation is
`bondDim_matchMatrix_ge`: *any* matrix-product / tensor-train representation of
such a state across the cut needs bond dimension at least `#(image u ∩ image v)`.
-/

open Finset Matrix
open scoped ComplexOrder

open ShorIrreducible

open IITTensorNetwork


variable {α β σ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [DecidableEq σ]

















/-! ### Closed-form Schmidt data -/

variable {u : α → σ} {v : β → σ} {c : ℝ}





/-! ### The balanced case: a flat, incompressible Schmidt spectrum -/




/-! ### Function.Injective labellings: automatically flat -/

theorem ShorIrreducible.entanglementEntropy_matchMatrix_of_injective(hu : Function.Injective u)
    (hv : Function.Injective v)
    (hnorm : c ^ 2 * ((matchSet u v).card : ℝ) = 1) (hne : (matchSet u v).Nonempty) :
    entanglementEntropy (matchMatrix u v c) = Real.log ((matchSet u v).card) := by sorry
