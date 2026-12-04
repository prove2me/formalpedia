-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_inwardNativeGuard
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:17:18.597498+00:00
-- url     : https://prove2.me/submissions/6bea0823-381f-4246-bdaa-9cbe48c2d2fa

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas











/-- A wide original base supplies one inward direction on each axis.
At a physical boundary contact that direction is forced, so mixed upper
and lower outer corners use the same literal formulas. -/
theorem exists_openCorner_inward_hull (B F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (hn : F.IsNestedIn B)
    (hf : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j)
    (hB : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ B.upper j - B.lower j) :
    ∃ reverse : Fin 3 → Bool,
      (openCornerHull (openCornerAnchor F reverse) reverse reach).IsNestedIn B ∧
      (∀ j, F.lower j = B.lower j → reverse j = false) ∧
      (∀ j, F.upper j = B.upper j → reverse j = true) := by
  let reverse (j : Fin 3) := decide (B.upper j < F.lower j + (reach j : ℤ))
  refine ⟨reverse, ?_, ?_, ?_⟩
  · intro j
    have hw := hB j
    have h := hf j
    obtain ⟨hl, ho, hu⟩ := hn j
    have hNonneg : (0 : ℤ) ≤ reach j := Int.natCast_nonneg _
    by_cases hroom : B.upper j < F.lower j + (reach j : ℤ)
    · simp [openCornerHull, openCornerBox, openCornerAnchor, reverse, hroom]
      omega
    · simp [openCornerHull, openCornerBox, openCornerAnchor, reverse, hroom]
      omega
  · intro j hcontact
    have h := hB j
    have hf' : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hn' : ¬ B.upper j < F.lower j + (reach j : ℤ) := by omega
    simp [reverse, hn']
  · intro j hcontact
    have h := hf j
    have hf' : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hp : B.upper j < F.lower j + (reach j : ℤ) := by omega
    simp [reverse, hp]











































end ContinuousRectangleTilings

end

/-! Choose actual bounded guard neighborhoods with literal ambient contact. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Choose an inward orientation for a guard with an assigned travel
budget. The near collar is clipped only at a literal ambient contact.
The other case uses exactly the prescribed positive collar. -/
theorem exists_inwardNativeGuard_p2mProof_59d377c61972 (ambient F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (near radius : ℕ)
    (hNested : F.IsNestedIn ambient) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j) (hRadius : ∀ j, reach j ≤ radius) (hNearRadius : near ≤ radius)
    (hWidth : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (F.lower j = ambient.lower j ∨ (near : ℤ) ≤ F.lower j - ambient.lower j) ∧
      (F.upper j = ambient.upper j ∨ (near : ℤ) ≤ ambient.upper j - F.upper j)) :
    ∃ (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3),
      let a := openCornerAnchor F s
      F.IsNestedIn G ∧ G.IsNestedIn ambient ∧
      (∀ j, openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j = -(near : ℤ)) ∧
      (∀ j, openCornerAmbientHi a s G j = (reach j : ℤ)) ∧
      (∀ j, F.lower j - (radius : ℤ) ≤ G.lower j ∧ G.upper j ≤ F.upper j + (radius : ℤ)) := by
  obtain ⟨s, hHull, _, _⟩ := exists_openCorner_inward_hull ambient F f reach hNested hSize hReach hWidth
  let a := openCornerAnchor F s
  let l (j : Fin 3) : ℤ :=
    if openCornerAmbientLo a s ambient j = 0 then 0 else -(near : ℤ)
  let G := openCornerBox a s l (fun j => (reach j : ℤ))
  have hLo (j : Fin 3) : l j = 0 ∨ l j = -(near : ℤ) := by
    by_cases he : openCornerAmbientLo a s ambient j = 0
    · exact Or.inl (if_pos he)
    · exact Or.inr (if_neg he)
  have hNlo (j : Fin 3) : (-(near : ℤ)) ≤ l j ∧ l j ≤ 0 := by
    have h : (0 : ℤ) ≤ near := Int.natCast_nonneg _
    rcases hLo j with h | h <;> omega
  have hMargin (j : Fin 3) : openCornerAmbientLo a s ambient j ≤ l j := by
    by_cases hj : openCornerAmbientLo a s ambient j = 0
    · simp [l, hj]
    · have h := hGap j
      cases hs : s j
      · have hn : F.lower j ≠ ambient.lower j := by
          intro he
          exact hj (by simp [a, openCornerAmbientLo, openCornerAnchor, hs, he])
        have h' := h.1.resolve_left hn
        simp [l, a, openCornerAmbientLo, openCornerAnchor, hs]
        omega
      · have hn : F.upper j ≠ ambient.upper j := by
          intro he
          exact hj (by simp [a, openCornerAmbientLo, openCornerAnchor, hs, he])
        have h' := h.2.resolve_left hn
        simp [l, a, openCornerAmbientLo, openCornerAnchor, hs]
        omega
  refine ⟨s, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hl := (hNlo j).2
    have hr : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hs := hSize j
    have hn := (hNested j).2.1
    cases hh : s j <;> simp [G, openCornerBox, a, openCornerAnchor, hh] <;> omega
  · intro j
    have h := hHull j
    have hn := hNlo j
    have hr : (0 : ℤ) ≤ reach j := Int.natCast_nonneg _
    have hp := hMargin j
    cases hs : s j <;>
      simp [G, a, openCornerHull, openCornerBox, openCornerAnchor, openCornerAmbientLo, hs] at h hp ⊢ <;> omega
  · intro j
    have he : openCornerAmbientLo a s G j = l j := by
      cases hs : s j <;> simp [G, openCornerBox, openCornerAmbientLo, hs]
    rw [he]
    exact hLo j
  · intro j
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAmbientHi, hs]
  · intro j
    have ha : (reach j : ℤ) ≤ radius := Int.ofNat_le.mpr (hRadius j)
    have hb : (near : ℤ) ≤ radius := Int.ofNat_le.mpr hNearRadius
    have hc := hNlo j
    have hn := (hNested j).2.1
    cases hs : s j <;> simp [G, a, openCornerBox, openCornerAnchor, hs] <;> omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_inwardNativeGuard_p2mProof_59d377c61972 := @ContinuousRectangleTilings.exists_inwardNativeGuard_p2mProof_59d377c61972
