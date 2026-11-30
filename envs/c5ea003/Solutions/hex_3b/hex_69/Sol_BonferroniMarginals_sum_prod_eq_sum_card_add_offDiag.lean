-- Prove2me | solution 1 for BonferroniMarginals.sum_prod_eq_sum_card_add_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T20:17:38.817704+00:00
-- url     : https://prove2.me/submissions/9110fbe1-5412-449f-beba-b2e2dfc5f16b

-- Sol generated from MachineLearning/BonferroniMarginals/Core.lean
import Mathlib
import Definitions.hex_42.hex_95.Def_MachineLearning_BonferroniMarginals_Core

/-!
# The Bonferroni machinery: multiplicity calculus for arbitrary finite families

This file builds, from scratch and for an *arbitrary* finite family
`A : ι → Finset Ω` indexed by a finite set `I : Finset ι`, the exact
book-keeping that underlies every Bonferroni-type inequality.

The organising object is the **multiplicity** (or *degree*, or *coverage
count*) function
`mult I A x = #{i ∈ I | x ∈ A i}`.
All first- and second-order *marginals* of the family are moments of `mult`
on the cover `⋃ i ∈ I, A i`:

* `sum_mult_eq_sum_card` : `∑ₓ mult x = ∑ᵢ |Aᵢ|`  (first marginal moment)
* `sum_mult_sq_eq_sum_prod` : `∑ₓ (mult x)² = ∑_{(i,j)} |Aᵢ ∩ Aⱼ|` (second)
* `sum_offDiag_eq` : the off-diagonal part is `∑ₓ mult x * (mult x - 1)`.

From these two identities the whole machinery follows:

* `card_sum_le_card_biUnion_add_offDiag` — the **second Bonferroni inequality**
  in its off-diagonal (unordered-pair-free) form.
* `card_doubleCollision_mul_le` — the **double-collision bound**: twice the
  number of points covered at least twice is at most the pairwise-overlap mass.
* `sq_sum_card_le_card_cover_mul_sum_prod` — the **Cauchy–Schwarz upgrade**
  `(∑ᵢ |Aᵢ|)² ≤ |cover| · ∑_{(i,j)} |Aᵢ ∩ Aⱼ|`, which is strictly stronger than
  Bonferroni whenever the family is far from a partition.

Machine-learning reading: `Ω` is a finite sample space, `A i` the set of samples
on which hypothesis `i` fails (its *bad event*), `|A i|` the first marginal,
`|A i ∩ A j|` the second.  `mult` is the number of ensemble members that fail
at a given sample, `cover` is the set of samples on which the ensemble is not
unanimously correct, and `doubleCollision` is the set of samples where the
failures are *correlated*.
-/

open BonferroniMarginals

open Finset

variable {Ω ι : Type*} [DecidableEq Ω]
variable {I : Finset ι} {A : ι → Finset Ω}

/-! ## The multiplicity function -/









/-! ## The two moment identities -/







/-! ## The Bonferroni machinery -/




/-! ## The Cauchy–Schwarz upgrade

The Bonferroni inequality uses the pointwise bound `2d ≤ 1 + d²`.  Summing the
*sharp* Cauchy–Schwarz inequality instead gives a bound that is strictly
stronger for families that are far from a partition. -/




open BonferroniMarginals in
theorem solution[DecidableEq ι] (I : Finset ι) (A : ι → Finset Ω) :
    ∑ p ∈ I ×ˢ I, (A p.1 ∩ A p.2).card
      = ∑ i ∈ I, (A i).card + ∑ p ∈ I.offDiag, (A p.1 ∩ A p.2).card := by
  rw [← Finset.diag_union_offDiag (s := I),
    Finset.sum_union (Finset.disjoint_diag_offDiag I)]
  congr 1
  have hdiag : I.diag = I.image (fun a => (a, a)) := by
    ext p
    simp only [Finset.mem_diag, Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, rfl, h2⟩
    · rintro ⟨a, ha, h1, h2⟩; exact ⟨h1 ▸ ha, h1 ▸ h2⟩
  rw [hdiag, Finset.sum_image (by intro a _ b _ h; simpa using congrArg Prod.fst h)]
  simp
