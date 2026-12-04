-- Prove2me | Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
-- name    : RectangleTilingsPaletteBoundaryGaps
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:07:28.306742+00:00
-- url     : https://prove2.me/theorems/16997331-403d-59e4-a128-b49bc612524e
-- title:
--   RectangleTilingsPaletteBoundaryGaps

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
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion

/-!
# Actual palette clearance at coarse owner boundaries

Cut coordinates cross their displayed plane. Other bounded coordinates
lie in private lanes away from that plane. Distinct actual endpoint planes
are separated by the regulated gap, so clipping a carrier to an actual
owner leaves either contact or the prescribed medium boundary clearance.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical











def CoreRodPaletteKind.IsCutAxis : CoreRodPaletteKind → Fin 4 → Prop
  | .core cuts, i => i ∈ cuts
  | .rod face _, i => i = face

def CoreRodPaletteKind.IsBoundedAxis : CoreRodPaletteKind → Fin 4 → Prop
  | .core _, _ => True
  | .rod _ run, i => i ≠ run







end ContinuousRectangleTilings


