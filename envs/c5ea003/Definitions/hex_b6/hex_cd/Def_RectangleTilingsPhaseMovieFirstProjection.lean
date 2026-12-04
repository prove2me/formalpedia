-- Prove2me | Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
-- name    : RectangleTilingsPhaseMovieFirstProjection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:35:29.625479+00:00
-- url     : https://prove2.me/theorems/b6cd32e3-405d-543b-b10a-347ec0fd60e0
-- title:
--   RectangleTilingsPhaseMovieFirstProjection

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_8a.hex_28.Def_RectangleTilingsPrivateWrapperSliceExterior
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

 theorem exists_phaseLateralCoordinate (movie : Fin 4) (axis : Fin 3)
    (e : Fin 3 ≃ Fin 3) (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (j : Fin 2) :
    ∃ k : Fin 2, movie.succAbove (axis.succAbove k) = (movie.succAbove axis).succAbove (e j.succ) := by
  let target := movie.succAbove axis
  let coordinate := target.succAbove (e j.succ)
  have hNotMovie : coordinate ≠ movie := by
    intro h
    have he : e j.succ = e 0 := Fin.succAbove_right_injective (h.trans hMovie.symm)
    exact (Fin.succ_ne_zero j) (e.injective he)
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hNotMovie
  have hq' : q ≠ axis := by
    intro h
    have he : coordinate = target := hq.symm.trans (congrArg movie.succAbove h)
    exact (Fin.succAbove_ne _ _) he
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hq'
  exact ⟨k, (congrArg movie.succAbove hk).trans hq⟩

def phaseLateralEquiv (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) : Fin 2 ≃ Fin 2 := by
  let f (j : Fin 2) := (exists_phaseLateralCoordinate movie axis e hMovie j).choose
  have hF (j : Fin 2) : movie.succAbove (axis.succAbove (f j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
    (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec
  have hInj : Function.Injective f := by
    intro l r h
    have he : e l.succ = e r.succ := Fin.succAbove_right_injective (by rw [← hF l, ← hF r, h])
    exact Fin.succ_injective _ (e.injective he)
  exact Equiv.ofBijective f ⟨hInj, Finite.surjective_of_injective hInj⟩



def phaseLateralBox (B : HalfOpenLatticeBox 3) (axis : Fin 3) (e : Fin 2 ≃ Fin 2) :
    HalfOpenLatticeBox 2 :=
  ⟨fun j => B.lower (axis.succAbove (e j)), fun j => B.upper (axis.succAbove (e j))⟩





end ContinuousRectangleTilings


