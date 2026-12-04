-- Prove2me | Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
-- name    : RectangleTilingsLiteralStageLimits
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:11.408717+00:00
-- url     : https://prove2.me/theorems/a46ea30c-63c9-5bcc-ad70-91f1944c6fc2
-- title:
--   RectangleTilingsLiteralStageLimits

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Common stream bounds for independently compiled pieces of a movie band. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Increase only the numerical limits. Literal boxes and stream
indices remain identical, so a common cutoff can be used in one stage. -/
def ProjectedArray.LiteralMoviePorts.widenLimits {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {upper bound upper' bound' : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (hUpper : upper ≤ upper') (hCount : bound ≤ bound') :
    LiteralMoviePorts M movie face upper' bound' forward U where
  count := S.count
  count_le := S.count_le.trans hCount
  box := S.box
  normal := S.normal
  normal_ne := S.normal_ne
  normal_pos := S.normal_pos
  periodic := S.periodic
  transverse := fun t j h => ⟨(S.transverse t j h).1,
    (S.transverse t j h).2.trans (Int.ofNat_le.mpr hUpper)⟩
  on_face := S.on_face
  disjoint := S.disjoint
  cover := S.cover

/-- The positive stage certificate retains its literal readback under
a common structural stream limit. -/
def LiteralCohortStageCertificate.widenLimits {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound upper' bound' height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (hUpper : upper ≤ upper') (hCount : bound ≤ bound') :
    LiteralCohortStageCertificate P M movie scale upper' bound' start cut height arena input a where
  cutFits := C.cutFits
  inputFits := C.inputFits
  arrayFits := C.arrayFits
  arrayHeight := C.arrayHeight
  arrayDisjoint := C.arrayDisjoint
  ports := C.ports
  streams := C.streams.widenLimits hUpper hCount
  portsContained := C.portsContained
  positive := C.positive

end ContinuousRectangleTilings


