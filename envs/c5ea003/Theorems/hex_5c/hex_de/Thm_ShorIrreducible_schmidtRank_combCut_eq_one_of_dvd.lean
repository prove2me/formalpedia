-- Prove2me | Theorems.hex_5c.hex_de.Thm_ShorIrreducible_schmidtRank_combCut_eq_one_of_dvd
-- name    : ShorIrreducible.schmidtRank_combCut_eq_one_of_dvd
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T16:14:07.335053+00:00
-- url     : https://prove2.me/theorems/5cdece92-32f3-4409-aafb-8e8bb35533bd
-- title:
--   **The comb factorizes across the cut exactly when the low half already
-- statement:
--   **The comb factorizes across the cut exactly when the low half already
--   resolves the period.**  If `r ∣ B` the high half carries no information about
--   the residue and the Schmidt rank collapses to `1`: this is the (classically
--   easy) small-`r`-divides-`B` corner, the only place where a bond dimension below
--   `r` occurs.
--
--   ```lean
--   theorem ShorIrreducible.schmidtRank_combCut_eq_one_of_dvd(hamp : amp ≠ 0) (hdvd : r ∣ B) (hC : 0 < C)
--       (hB : r ≤ B) :
--       schmidtRank (combCutMatrix B C r x0 amp) = 1 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ShorCombState.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ShorCombState.lean#L207

-- Thm stub generated from Novelty/ShorCombState.lean
import Mathlib
import Definitions.hex_28.hex_ea.Def_Novelty_IITTensorNetworkSchmidt
import Definitions.hex_ef.hex_1f.Def_Novelty_ShorCombState
import Definitions.hex_46.hex_a5.Def_Novelty_ShorFullState

/-! # The periodic comb across a register cut: bond dimension is the order

After the function register of Shor's algorithm is measured, the exponent
register is left in the **periodic comb**

`c_x = [x ≡ x₀ (mod r)]`  (suitably normalized),  `x < Q = B * C`,

which is the *input of the quantum Fourier transform*.  A tensor-train / MPS
emulation cuts the exponent register into a low part `b < B` and a high part
`c < C` via `x = b + B·c`.  This file computes the Schmidt data of the comb
across such a cut.

Writing `combCutMatrix B C r x₀ amp` for the coefficient matrix of the comb
across the cut, the main results are:

* `combCutMatrix_eq_matchMatrix` : the comb across a cut is a fibre-matching
  state for the labels `b ↦ b mod r` and `c ↦ x₀ - B·c mod r`;
* `schmidtRank_combCut_le` : the Schmidt rank is at most `min r (min B C)` —
  the cut can never see more than the order;
* `schmidtRank_combCut_eq` : if `gcd(B, r) = 1` (automatic for a power-of-two
  cut of an *odd* order) and `r ≤ B`, `r ≤ C`, then the Schmidt rank is
  **exactly `r`**, and hence `bondDim_combCut_ge` : every MPS representation of
  the comb across that cut has bond dimension at least `r`;
* `flatSchmidtSpectrum_combCut` : in the opposite regime `B ≤ r`, `C ≤ r` the
  Schmidt spectrum is *flat* — all singular values are equal, so there is no
  tail to truncate;
* `schmidtRank_combCut_eq_one_of_dvd` : the *only* way the comb factorizes
  across the cut is `r ∣ B`, i.e. when the low half of the register already
  resolves the period.  This is the sharp form of the folklore
  `D = Θ(min(r, Q/r))`.
-/

open Finset Matrix
open scoped ComplexOrder

open ShorIrreducible

open IITTensorNetwork


variable {B C r x0 : ℕ} [NeZero r] {amp : ℝ}





/-! ### The generic upper bound -/



/-! ### The exponential regime: rank exactly `r` -/






/-! ### The flat regime: no singular-value tail to truncate -/





/-! ### The degenerate regime -/

theorem ShorIrreducible.schmidtRank_combCut_eq_one_of_dvd(hamp : amp ≠ 0) (hdvd : r ∣ B) (hC : 0 < C)
    (hB : r ≤ B) :
    schmidtRank (combCutMatrix B C r x0 amp) = 1 := by sorry
