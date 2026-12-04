-- Prove2me | Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
-- name    : RectangleTilingsNativePhaseSliceReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:46.709837+00:00
-- url     : https://prove2.me/theorems/23f4e1e0-e63c-58fe-bb42-2eb662952eee
-- title:
--   RectangleTilingsNativePhaseSliceReadback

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_8a.hex_28.Def_RectangleTilingsPrivateWrapperSliceExterior
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection

/-! The native normal-zero construction uses the literal lateral order
of the movie processor. Its planar paths lift to the exact slot products. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

def phaseNativeFirstEquiv (axis : Fin 3) (f : Fin 2 ≃ Fin 2) : Fin 3 ≃ Fin 3 := by
  let c : Fin 3 → Fin 3 := Fin.cases axis (fun j => axis.succAbove (f j))
  have hinj : Function.Injective c := by
    intro i j h
    by_cases hi : i = 0
    · subst i
      by_contra hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hj)
      exact Fin.succAbove_ne axis (f k) h.symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      by_cases hj : j = 0
      · subst j
        exact (Fin.succAbove_ne axis (f k) h).elim
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact congrArg Fin.succ (f.injective (Fin.succAbove_right_injective h))
  exact Equiv.ofBijective c ⟨hinj, Finite.surjective_of_injective hinj⟩

@[simp] theorem phaseNativeFirstEquiv_zero (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    phaseNativeFirstEquiv axis f 0 = axis := rfl

@[simp] theorem phaseNativeFirstEquiv_succ (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (j : Fin 2) :
    phaseNativeFirstEquiv axis f j.succ = axis.succAbove (f j) := rfl









end ContinuousRectangleTilings


