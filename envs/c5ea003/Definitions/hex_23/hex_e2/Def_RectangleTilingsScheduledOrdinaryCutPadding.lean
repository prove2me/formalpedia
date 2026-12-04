-- Prove2me | Definitions.hex_23.hex_e2.Def_RectangleTilingsScheduledOrdinaryCutPadding
-- name    : RectangleTilingsScheduledOrdinaryCutPadding
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:04.265509+00:00
-- url     : https://prove2.me/theorems/23e224eb-308c-5680-8202-4cd1c370fa6e
-- title:
--   RectangleTilingsScheduledOrdinaryCutPadding

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation

/-! Literal ordinary endpoints inherit their scheduled padding at either orientation. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- An ordinary physical endpoint strictly inside a band's span belongs to that
same scheduled cluster, including when the band abuts a phase cap. -/
theorem ordinary_endpoint_padding
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    {p : ι} (hp : p ∈ I) (hKind : (kind p).isBaseRun = false) (ending : Bool) :
    let z := if ending then (B p).upper movie else (B p).lower movie
    (S.band C).lower < z → z < (S.band C).upper →
    (S.band C).lower + (S.padding : ℤ) ≤ z ∧ z + (S.padding : ℤ) ≤ (S.band C).upper := by
  intro z hl hu
  have hC' : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hBottom, _, hTop, _⟩ := S.band_bounds C hC'
  have hWall : z ≠ (if ending then A.upper movie else A.lower movie) := by
    cases ending
    · change z ≠ A.lower movie
      have hn := Int.natCast_nonneg bottom
      omega
    · change z ≠ A.upper movie
      have hn := Int.natCast_nonneg top
      omega
  have hOwner : ∃ D ∈ S.clusters,
      (S.band D).lower + (S.padding : ℤ) ≤ z ∧ z + (S.padding : ℤ) ≤ (S.band D).upper := by
    cases ending
    · change (B p).lower movie ≠ A.lower movie at hWall
      obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events p hp hKind).1 hWall
      exact ⟨D, hD, hlo, hhi⟩
    · change (B p).upper movie ≠ A.upper movie at hWall
      obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events p hp hKind).2 hWall
      exact ⟨D, hD, hlo, hhi⟩
  obtain ⟨D, hD, hlo, hhi⟩ := hOwner
  have hDC : D = C := by
    by_contra hne
    have hD' : D ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hD)
    have hApart := distinct_movieBand_order S.ordered S.band S.order_separated hD' hC hne
    have hn := Int.natCast_nonneg S.padding
    rcases hApart with h | h <;> omega
  simpa only [hDC] using And.intro hlo hhi

/-- Trimming a scheduled event at its literal cuts uses its already selected
padding. Reflecting the entire subband switches the physical endpoint tag. -/
theorem oriented_ordinary_cut_padding
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (reverse : Bool) (before after : ℕ)
    (hLeft : sub.lower - (S.band C).lower + (max before after : ℕ) ≤ (S.padding : ℤ))
    (hRight : (S.band C).upper - sub.upper + (max before after : ℕ) ≤ (S.padding : ℤ)) :
    let regular := regularPhysicalMovieBandInventory I B movie kind sub
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let center := sub.lower + sub.upper
    let level (p : ι) := if reverse then center - ((B p).lower movie + (len p : ℤ)) else (B p).lower movie
    let finish := sub.lower + (sub.width : ℤ)
    ∀ z : Cut regular level len sub.lower finish,
      sub.lower + (before : ℤ) ≤ z.val ∧ z.val + (after : ℤ) ≤ finish := by
  intro regular len center level finish z
  have hFinish : finish = sub.upper := by dsimp only [finish]; rw [sub.width_cast]; omega
  obtain ⟨⟨p, ending⟩, ht, hz⟩ := Finset.mem_image.mp z.property
  obtain ⟨hp, hL, hLo, hHi⟩ := mem_tags.mp ht
  have hMem := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
  let rawBoundary := if reverse then !ending else ending
  let rawZ := if rawBoundary then (B p).upper movie else (B p).lower movie
  have hNonneg : 0 ≤ (B p).upper movie - (B p).lower movie := by
    by_contra! h
    have hz : len p = 0 := Int.toNat_eq_zero.mpr h.le
    exact (Nat.ne_of_gt (show 0 < len p from hL)) hz
  have hLen : (B p).lower movie + (len p : ℤ) = (B p).upper movie := by
    have he := Int.toNat_of_nonneg hNonneg
    change (len p : ℤ) = (B p).upper movie - (B p).lower movie at he
    omega
  have hzDir : z.val = if reverse then center - rawZ else rawZ := by
    rw [← hz]
    cases reverse <;> cases ending <;>
      simp [LiteralCohortTags.height, level, rawBoundary, rawZ, hLen]
    omega
  have hzInterior : sub.lower < z.val ∧ z.val < sub.upper :=
    ⟨hz ▸ hLo, hFinish ▸ hz ▸ hHi⟩
  have hZInside : sub.lower < rawZ ∧ rawZ < sub.upper := by
    cases reverse
    · change z.val = rawZ at hzDir
      omega
    · change z.val = sub.lower + sub.upper - rawZ at hzDir
      omega
  have hRawPadding := S.ordinary_endpoint_padding C hC hMem.1.1 hMem.2 rawBoundary
    (hSub.1.trans_lt hZInside.1) (hZInside.2.trans_le hSub.2)
  have hLeftMax : (before : ℤ) ≤ ((max before after : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hRightMax : (after : ℤ) ≤ ((max before after : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
  rcases hRawPadding with ⟨hRawLo, hRawHi⟩
  change (S.band C).lower + (S.padding : ℤ) ≤ rawZ at hRawLo
  change rawZ + (S.padding : ℤ) ≤ (S.band C).upper at hRawHi
  have hBounds : sub.lower + (before : ℤ) ≤ z.val ∧ z.val + (after : ℤ) ≤ sub.upper := by
    cases reverse
    · change z.val = rawZ at hzDir
      omega
    · change z.val = sub.lower + sub.upper - rawZ at hzDir
      omega
  exact ⟨hBounds.1, hBounds.2.trans hFinish.ge⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie


