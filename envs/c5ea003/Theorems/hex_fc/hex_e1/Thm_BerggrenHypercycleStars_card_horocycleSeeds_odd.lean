-- Prove2me | Theorems.hex_fc.hex_e1.Thm_BerggrenHypercycleStars_card_horocycleSeeds_odd
-- name    : BerggrenHypercycleStars.card_horocycleSeeds_odd
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:33:24.571205+00:00
-- url     : https://prove2.me/theorems/fce1faf4-5ff0-4ffd-90f0-02934a7b3fc0
-- title:
--   Horocycle census, odd case.
-- statement:
--   **Horocycle census, odd case.** If `m ≥ 3` is odd, the horocycle at height `1/m` carries
--   exactly `φ(m)/2` Berggren nodes: the totatives of `m` split into two classes of equal size by
--   parity, and only the even ones give seeds.
--
--   ```lean
--   theorem BerggrenHypercycleStars.card_horocycleSeeds_odd(m : ℕ) (hm : m % 2 = 1) (hm3 : 3 ≤ m) :
--       2 * (horocycleSeeds m).card = Nat.totient m := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/BerggrenStars/HorocycleCensus.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/BerggrenStars/HorocycleCensus.lean#L69

-- Thm stub generated from Cryptography/BerggrenStars/HorocycleCensus.lean
import Mathlib
import Definitions.hex_3e.hex_76.Def_Cryptography_BerggrenStars_HorocycleCensus
import Definitions.hex_d5.hex_db.Def_Cryptography_BerggrenStars_HypercycleStars

/-!
# The curves of the Berggren picture: horocycle census

Besides the *stars* of hypercycles studied in `Cryptography.BerggrenStars.HypercycleStars`,
a picture of the Berggren tree embedded in the Poincaré half-plane by `z(m,n) = (n+i)/m` shows a
second family of curves: the **horizontal lines**, which are the horocycles based at the boundary
point `∞`. The nodes at height `1/m` are exactly the Euclid seeds with first coordinate `m`.

## Main results

* `card_horocycleSeeds_even`, `card_horocycleSeeds_odd` : an exact census of each horocycle.
  The horocycle at height `1/m` carries exactly `φ(m)` nodes when `m` is even, and exactly
  `φ(m)/2` nodes when `m` is odd — Euler's totient is the *occupation number* of the horocycle.
* `horocycleSeeds_nonempty` : every horocycle at height `1/m` with `m ≥ 2` is occupied.
* `horocycle_pairwise_separated` : the nodes on one horocycle are uniformly separated, at
  pairwise hyperbolic distance at least `arcosh (3/2)`, however deep in the tree they lie. So
  the horizontal curves of the picture are *uniformly discrete* point sets, in sharp contrast
  with the hypercycle rays, along which the nodes accumulate (`step_along_spoke_tendsto_zero`).
-/

open BerggrenHypercycleStars

open Real UpperHalfPlane

theorem BerggrenHypercycleStars.card_horocycleSeeds_odd(m : ℕ) (hm : m % 2 = 1) (hm3 : 3 ≤ m) :
    2 * (horocycleSeeds m).card = Nat.totient m := by sorry
