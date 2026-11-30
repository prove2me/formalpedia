-- Prove2me | Theorems.hex_f2.hex_dc.Thm_LibraryOfBabel_card_occursAt
-- name    : LibraryOfBabel.card_occursAt
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:53:17.784805+00:00
-- url     : https://prove2.me/theorems/f2dc3c12-7c03-46e6-8177-ee321af3262e
-- title:
--   Pattern-occurrence count.
-- statement:
--   **Pattern-occurrence count.** For an *injective* family of `m` positions
--   `idx`, the number of volumes carrying a prescribed length-`m` pattern `p` there
--   is exactly `A ^ (L - m)`.  This is the exact count "how many books contain this
--   exact passage at these exact positions".
--
--   ```lean
--   theorem LibraryOfBabel.card_occursAt{A L m : ℕ} (idx : Fin m → Fin L) (hidx : Function.Injective idx)
--       (p : Fin m → Fin A) :
--       Nat.card {s : Volume A L // OccursAt idx p s} = A ^ (L - m) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/LibraryOfBabel/Basic.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/LibraryOfBabel/Basic.lean#L86

-- Thm stub generated from Cryptography/LibraryOfBabel/Basic.lean
import Mathlib
import Definitions.hex_dd.hex_4f.Def_Cryptography_LibraryOfBabel_Basic
/-
# The Library of Babel: Combinatorics of the Universal Library (Core)

Borges' *Library of Babel* is the set of **all** books of a fixed length over a
fixed alphabet.  We formalise a *volume* as a function `Fin L → Fin A` (a string
of `L` symbols drawn from an alphabet of size `A`), and the whole Library as the
finite type of all such volumes.

## Main Results (this file)

1. **Library size** (`card_volume`): the Library has exactly `A ^ L` volumes.
   For Borges' parameters `A = 25`, `L = 1312000` this is `25 ^ 1312000`.

2. **Constrained-content count** (`card_matchesOn`): the number of volumes whose
   content is prescribed on a set `S` of `S.card` positions is exactly
   `A ^ (L - S.card)` — fixing a symbol removes exactly one factor of `A`.

3. **Pattern-occurrence count** (`card_occursAt`): for an injective family of
   `m` positions, the number of volumes carrying a prescribed length-`m` pattern
   there is `A ^ (L - m)`.  This is the exact "how many books contain this exact
   passage at this exact place" count that underlies the probability estimates.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): the size of the Library is `A^L`, and fixing the text
on `d` positions divides the population by `A^d`.  Both are combinatorial
counting facts, but they are the quantitative backbone of every "probability of
finding meaning" statement in the theme.

Experiment (Experimenter): computed small cases.  `A=4, L=2` gives `16` volumes;
fixing one position leaves `4 = 4^(2-1)`.  `A=2, L=3` gives `8`; a fixed length-2
window leaves `2 = 2^(3-2)`.  All match `A^(L-d)`.

Analysis (Analyst): the clean proof is the bijection
`{s // s = p on S} ≃ (Sᶜ → Fin A)` (restrict / glue), giving `A^(L - S.card)`.
The pattern version follows by taking `S` to be the (injective) image of the
window index family, whose cardinality is `m`.  We phrase the counts with
`Nat.card` (instance-independent) to avoid a `Fintype` instance diamond that
appears once the whole of Mathlib is in scope.
-/

open Finset Fintype Function

open LibraryOfBabel

theorem LibraryOfBabel.card_occursAt{A L m : ℕ} (idx : Fin m → Fin L) (hidx : Function.Injective idx)
    (p : Fin m → Fin A) :
    Nat.card {s : Volume A L // OccursAt idx p s} = A ^ (L - m) := by sorry
