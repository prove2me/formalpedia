-- Prove2me | Theorems.hex_ae.hex_9e.Thm_BonferroniMarginals_card_cover_mul_defect_eq_gap
-- name    : BonferroniMarginals.card_cover_mul_defect_eq_gap
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:26:29.135733+00:00
-- url     : https://prove2.me/theorems/ae9ef629-51d4-452f-a162-dd20bae7091e
-- title:
--   The Bonferroni defect is controlled by the gap on unit-average families.
-- statement:
--   **The Bonferroni defect is controlled by the gap on unit-average families.**
--   If the family covers each point once on average — `∑ᵢ|Aᵢ| = |cover|` — then the
--   Bonferroni defect `∑ₓ (mult x − 1)²` equals the Cauchy–Schwarz gap divided by
--   `|cover|`; in the division-free form, `|cover| · defect = gap`.
--
--   ```lean
--   theorem BonferroniMarginals.card_cover_mul_defect_eq_gap(I : Finset ι) (A : ι → Finset Ω)
--       (havg : ∑ x ∈ cover I A, mult I A x = (cover I A).card) :
--       ((cover I A).card : ℤ) * (∑ x ∈ cover I A, ((mult I A x : ℤ) - 1) ^ 2)
--         = csGap I A := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/BonferroniMarginals/Stability.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/BonferroniMarginals/Stability.lean#L132

-- Thm stub generated from MachineLearning/BonferroniMarginals/Stability.lean
import Mathlib
import Definitions.hex_42.hex_95.Def_MachineLearning_BonferroniMarginals_Core
import Definitions.hex_48.hex_cb.Def_MachineLearning_BonferroniMarginals_HigherOrderNecessity
import Definitions.hex_2b.hex_5c.Def_MachineLearning_BonferroniMarginals_Stability

/-!
# Quantitative rigidity: near-tightness forces near-regularity

`Rigidity.lean` characterises *exact* equality in the second-moment bound
`(∑ᵢ|Aᵢ|)² ≤ |cover| · ∑_{(i,j)}|Aᵢ ∩ Aⱼ|`: it holds iff the coverage
multiplicity is constant.  Exact statements of that kind are fragile, so this
file upgrades the characterisation to a **stability** statement with an explicit
modulus.

Main results.

* `sq_spread_le_gap` — for any two covered points `x, y`,
  `(mult x − mult y)² ≤ |cover|·∑_{(i,j)}|Aᵢ∩Aⱼ| − (∑ᵢ|Aᵢ|)²`.
  The whole spread of the multiplicity function is controlled by the square root
  of the Cauchy–Schwarz gap.
* `regular_of_gap_zero` — the exact rigidity statement re-derived as the
  degenerate case, and `mult_eq_of_gap_lt_one` : a gap smaller than `1` already
  forces exact regularity (the gap is an integer).
* `bonferroni_defect_le_gap` — the Bonferroni defect `∑ₓ(mult x − 1)²` of
  `Rigidity.lean` is itself controlled: for a family whose Cauchy–Schwarz gap is
  `g` and whose average multiplicity is `1`, the defect is at most `g`.

Machine-learning reading: an ensemble whose second-order statistics are within
`g` of the Corrádi extremal profile has all coverage multiplicities within
`√g` of each other — the failure mass is *uniformly* spread, quantitatively.
-/

open BonferroniMarginals

open Finset

variable {Ω ι : Type*} [DecidableEq Ω]
variable {I : Finset ι} {A : ι → Finset Ω}

theorem BonferroniMarginals.card_cover_mul_defect_eq_gap(I : Finset ι) (A : ι → Finset Ω)
    (havg : ∑ x ∈ cover I A, mult I A x = (cover I A).card) :
    ((cover I A).card : ℤ) * (∑ x ∈ cover I A, ((mult I A x : ℤ) - 1) ^ 2)
      = csGap I A := by sorry
