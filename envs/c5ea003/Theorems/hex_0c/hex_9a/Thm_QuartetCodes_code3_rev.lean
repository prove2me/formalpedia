-- Prove2me | Theorems.hex_0c.hex_9a.Thm_QuartetCodes_code3_rev
-- name    : QuartetCodes.code3_rev
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T21:27:35.65699+00:00
-- url     : https://prove2.me/theorems/0c9a1138-949d-4bc9-9b20-9c414207561b
-- title:
--   Reversing all positions leaves the quartet type unchanged.
-- statement:
--   Reversing all positions leaves the quartet type unchanged.
--
--   ```lean
--   theorem QuartetCodes.code3_rev{N p q r s : ℕ} (hp : p ≤ N) (hq : q ≤ N) (hr : r ≤ N) (hs : s ≤ N) :
--       code3 (N - p) (N - q) (N - r) (N - s) = code3 p q r s := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Combinatorics/QuartetCodesRate.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Combinatorics/QuartetCodesRate.lean#L43

-- Thm stub generated from Combinatorics/QuartetCodesRate.lean
import Mathlib
import Definitions.hex_d2.hex_5d.Def_Combinatorics_QuartetCodes
import Definitions.hex_65.hex_c0.Def_Combinatorics_QuartetCodesRate

/-!
# The caterpillar quartet code is at most half of the leaf orders

The quartet signature of a caterpillar is invariant under reversing the leaf order — an unrooted
tree does not remember which end of the caterpillar is first.  Consequently the *code* (the image
of the signature map inside the ternary cube) has at most `n!/2` words, which is the packing
statement complementing the lower-bound construction of `Combinatorics.QuartetCodes`: the trees
one may pick from are the codewords, and there are at most `n!/2` of them, while the ambient
ternary space has `3^(n choose 4)` points.

-- !-- Lab Notes -- !--
## Hypothesis (Hypothesizer)
Reversal is a symmetry of the quartet signature, so the signature map is at least two-to-one; more
symmetries (swapping the first two, resp. last two, leaves) should push the index to `8`, and the
five-leaf computation in `Combinatorics.QuartetCodesConsistency` (`15 = 5!/8`) says the index is
exactly `8`.

## Experiment (Experimenter)
The reversal invariance is proved here for *all* quadruples, degenerate ones included, because the
reversal `v ↦ N - v` flips every comparison at once.  (The other two symmetries genuinely need the
four leaves to be distinct: for the value transposition `0 ↔ 1` the degenerate quadruple
`(0,0,1,5)` changes its type, so those symmetries only act on the non-degenerate part.)

## Analysis (Analyst)
The index-2 bound is what a *global* symmetry gives; the remaining factor `4` comes from the two
local cherry symmetries at the ends of the caterpillar and is visible in the exact five-leaf count.

## Critique (Critic)
The bound is stated for the full signature function (all ordered quadruples), so it is a statement
about a concrete finite code and not about an equivalence class chosen for convenience.
-/

open Finset

open QuartetCodes


variable {n : ℕ}

theorem QuartetCodes.code3_rev{N p q r s : ℕ} (hp : p ≤ N) (hq : q ≤ N) (hr : r ≤ N) (hs : s ≤ N) :
    code3 (N - p) (N - q) (N - r) (N - s) = code3 p q r s := by sorry
