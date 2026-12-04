-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_nativeRoomGeometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:07:49.177113+00:00
-- url     : https://prove2.me/submissions/cdb8fe4c-817e-4b17-8d78-1d6b9f4a52aa

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_6a.hex_7f.Thm_ContinuousRectangleTilings_exists_boundaryControlledRegularEnclosures

/-! Boundary and nonspanning geometry retained by regular foreign enclosures. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxEnclosure_nested_of_ordered {d C : ℕ} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (lo hi : Fin d → ℕ)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C)
    (hOrder : ∀ j, (regularBoxEnclosure B C lo hi).lower j ≤ (regularBoxEnclosure B C lo hi).upper j) :
    (regularBoxEnclosure B C lo hi).IsNestedIn B := by
  intro j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) (hlo j) (Nat.zero_le (lo j))
  have hu := hm (hhi j) (le_refl (regularBoxWidth B j / C)) (hhi j)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hu
  exact ⟨hl, hOrder j, by change regularIntervalCut _ _ _ _ ≤ B.upper j; omega⟩





end ContinuousRectangleTilings

end

/-! Sparse fat cuts from literal regular-grid enclosure endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem regularBoxEnclosure_hasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (lo hi : Fin d → ℕ) (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C) : HasRegularEndpoints B C (regularBoxEnclosure B C lo hi) :=
  fun j => ⟨lo j, hlo j, hi j, hhi j, rfl, rfl⟩









end ContinuousRectangleTilings

end

/-! Actual clipped native rooms selected around bounded physical ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings



theorem exists_nativeRoomGeometry_p2mProof_c2f7148f794a {κ : Type} [Fintype κ] (C bound : ℕ) (hC : 0 < C)
    (ambient : HalfOpenLatticeBox 3) (port : κ → HalfOpenLatticeBox 3)
    (hAmbient : ∀ j, ((bound + C : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hNest : ∀ i, (port i).IsNestedIn ambient)
    (hPositive : ∀ i j, (port i).lower j < (port i).upper j)
    (hBound : ∀ i j, (port i).upper j - (port i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (port i).lower j = ambient.lower j ∨ (C : ℤ) ≤ (port i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (port i).upper j = ambient.upper j ∨ (C : ℤ) ≤ ambient.upper j - (port i).upper j) :
    ∃ room, NativeRoomGeometry C bound ambient port room := by
  classical
  have hB (j : Fin 3) : (C : ℤ) ≤ ambient.upper j - ambient.lower j := by
    have h := hAmbient j
    push_cast at h
    omega
  obtain ⟨lo, hi, hlo, hhi, hContains, hPadLower, hPadUpper, hContactLower, hContactUpper⟩ :=
    exists_boundaryControlledRegularEnclosures hC ambient Finset.univ port hB
      (fun i _ => hNest i) (fun i _ => hLower i) (fun i _ => hUpper i)
  let room (i : κ) := regularBoxEnclosure ambient C (lo i) (hi i)
  have hn (i : κ) (j : Fin 3) : (room i).lower j ≤ (port i).lower j ∧
      (port i).lower j ≤ (port i).upper j ∧ (port i).upper j ≤ (room i).upper j :=
    hContains i (Finset.mem_univ _) j
  have hInside (i : κ) : (room i).IsNestedIn ambient := by
    apply regularBoxEnclosure_nested_of_ordered hC ambient (lo i) (hi i) hB (hlo i) (hhi i)
    intro j
    change (room i).lower j ≤ (room i).upper j
    have h := hn i j
    omega
  have hExpansion (i : κ) (j : Fin 3) : (room i).upper j - (port i).upper j ≤ 3 * (C : ℤ) ∧
      (port i).lower j - (room i).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadUpper i (Finset.mem_univ _) j).2, (hPadLower i (Finset.mem_univ _) j).2⟩
  have hLowerPort (i : κ) (j : Fin 3) :
      ((port i).lower j = (room i).lower j ∧ (room i).lower j = ambient.lower j) ∨
        (C : ℤ) ≤ (port i).lower j - (room i).lower j := by
    rcases hContactLower i (Finset.mem_univ _) j with he | hg
    · exact Or.inl ⟨by have h := hn i j; have hi := hInside i j; omega,
        by have h := hn i j; have hi := hInside i j; omega⟩
    · exact Or.inr hg
  have hUpperPort (i : κ) (j : Fin 3) :
      ((port i).upper j = (room i).upper j ∧ (room i).upper j = ambient.upper j) ∨
        (C : ℤ) ≤ (room i).upper j - (port i).upper j := by
    rcases hContactUpper i (Finset.mem_univ _) j with he | hg
    · exact Or.inl ⟨by have h := hn i j; have hi := hInside i j; omega,
        by have h := hn i j; have hi := hInside i j; omega⟩
    · exact Or.inr hg
  refine ⟨room, ⟨(fun i => hContains i (Finset.mem_univ _)), hInside,
    (fun i => regularBoxEnclosure_hasRegularEndpoints ambient C (lo i) (hi i) (hlo i) (hhi i)),
    ?_, hExpansion, hLowerPort, hUpperPort⟩⟩
  intro i j
  have hN := hn i j
  have hE := hExpansion i j
  have hP := hPositive i j
  have hBnd := hBound i j
  constructor
  · rcases hLowerPort i j with ⟨hl, hlB⟩ | hl
    · rcases hUpperPort i j with ⟨hu, huB⟩ | hu
      · have hAmbient' := hAmbient j
        push_cast at hAmbient'
        omega
      · omega
    · omega
  · push_cast
    omega







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_nativeRoomGeometry_p2mProof_c2f7148f794a := @ContinuousRectangleTilings.exists_nativeRoomGeometry_p2mProof_c2f7148f794a
