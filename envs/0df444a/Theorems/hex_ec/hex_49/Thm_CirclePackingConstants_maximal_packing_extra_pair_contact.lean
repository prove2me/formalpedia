-- Prove2me | Theorems.hex_ec.hex_49.Thm_CirclePackingConstants_maximal_packing_extra_pair_contact
-- name    : CirclePackingConstants.maximal_packing_extra_pair_contact
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T07:00:35.815131+00:00
-- url     : https://prove2.me/theorems/ec497b51-9be4-5def-ae14-30ff064df771
-- title:
--   An additional pair contact in a globally optimal square packing
-- statement:
--   Suppose some configuration of $n\ge2$ points in the unit square attains the globally optimal squared separation $s^2$. There exists an optimal configuration touching all four sides in which each of the $2n$ displacement coordinates can be assigned a distinct incident active pair or wall contact. There is also a further active pair contact outside this assignment. In particular the 36-point optimum has a representative with at least 73 distinct active contacts.
--
--   The extra pair reflects global optimality. If one could fix all active wall coordinates and increase the first variation of every active pair distance simultaneously, a sufficiently small motion would strictly increase the minimum distance.
-- source:
--   Direct proof by compactness, a common first variation, linear rank and Hall's marriage theorem.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem maximal_packing_extra_pair_contact (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (p : Fin n → CirclePackingConstants.Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1)
    (hs : ∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (p i) (p j))
    (maximum : ∀ u : Fin n → CirclePackingConstants.Point,
      (∀ i, 0 ≤ (u i).1 ∧ (u i).1 ≤ 1 ∧ 0 ≤ (u i).2 ∧ (u i).2 ≤ 1) →
      ∃ i j, i ≠ j ∧ CirclePackingConstants.sqDist (u i) (u j) ≤ s^2) :
    ∃ q : Fin n → CirclePackingConstants.Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1=0) ∧ (∃ i, (q i).1=1) ∧ (∃ i, (q i).2=0) ∧ (∃ i, (q i).2=1) ∧
      (∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (q i) (q j)) ∧
      ∃ i j : Fin n, i< j ∧ CirclePackingConstants.sqDist (q i) (q j)=s^2 ∧
      ∃ f : (Fin n × Bool) → (Fin n × Bool) ⊕ (Fin n × Fin n),
        Function.Injective f ∧ (∀ a, f a ≠ Sum.inr (i,j)) ∧
        ∀ a, match f a with
          | .inl b => a=b ∧ ((if b.2 then (q b.1).2 else (q b.1).1)=0 ∨ (if b.2 then (q b.1).2 else (q b.1).1)=1)
          | .inr e => (a.1=e.1 ∨ a.1=e.2) ∧ e.1< e.2 ∧ CirclePackingConstants.sqDist (q e.1) (q e.2)=s^2 := by sorry
end CirclePackingConstants
