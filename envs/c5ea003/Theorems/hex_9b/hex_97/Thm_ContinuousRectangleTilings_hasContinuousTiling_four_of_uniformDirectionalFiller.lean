-- Prove2me | Theorems.hex_9b.hex_97.Thm_ContinuousRectangleTilings_hasContinuousTiling_four_of_uniformDirectionalFiller
-- name    : ContinuousRectangleTilings.hasContinuousTiling_four_of_uniformDirectionalFiller
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:25:45.016535+00:00
-- url     : https://prove2.me/theorems/9b97af8e-f9d4-53e6-a413-a216b2703933
-- title:
--   Global continuous tiling from a uniform directional filler
-- statement:
--   Let a four-dimensional palette have volume gcd one and satisfy the two-axis condition. If a positive terminal period is divisible by every tile side length and the palette has a uniform directional filler for this period with movie axis 3, then it admits a continuous tiling.
-- source:
--   Lean project Theorems/RectangleTilingsUniformDirectionalGlobal.lean, lines 20–83. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, signed face charges and placement (lines 169–192), §4, filling and continuity (lines 194–212).

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_4a.hex_15.Def_RectangleTilingsActualNumericalAssembly
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The full global D4 construction from the uniform directional filler

All macro weights, dimensions, actual regulated partitions, routes,
private colors, positive packet unions and continuous selections are
constructed. The terminal filler is the only remaining geometric theorem
assumed. Its modulus is any fixed positive common side multiple.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.hasContinuousTiling_four_of_uniformDirectionalFiller
    {P : Finset (Box 4)} {terminal : ℕ}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) (ht : 0 < terminal)
    (hSides : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ terminal)
    (filler : HasUniformDirectionalFiller P terminal (3 : Fin 4)) : HasContinuousTiling P := by sorry
