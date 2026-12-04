-- Prove2me | Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
-- name    : RectangleTilingsActualSelectedCorePadding
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:57:42.570939+00:00
-- url     : https://prove2.me/theorems/d3fdee99-22ef-52c0-815a-a01477e4c31c
-- title:
--   RectangleTilingsActualSelectedCorePadding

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
import Definitions.hex_06.hex_19.Def_RectangleTilingsActualFamilyEndpointPadding
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Endpoint padding for actual selected compact cores

The owner-domain and witness-chart hypotheses are derived from the real
joint fibre. A marking reach of seven coarse scales sees every endpoint
needed by the atomic-stratum construction. No four-plane junction is an
assumption of the padding theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical









def ProtectedCoreRelocation.toActualProtectedPositivePacket_of_cut_levels
    {nearFactor gap M extent pitch clearance padding slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4)
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent pitch clearance padding cuts slot)
    (hplane : ∀ i ∈ cuts, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hTile : FiniteRegionTiling P (runGeometryCells B)) :
    ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower slot (.core cuts) where
  center := actualCorePaletteBase S junction
  packet := T.toProtectedPositivePacket hTile
  levels i := by
    by_cases hi : i ∈ cuts
    · simpa only [actualCorePaletteBase, if_pos hi] using hplane i hi
    · simpa only [actualCorePaletteBase, if_neg hi] using (S.free_atom i hi).lower_mem
  near _ z hz := by
    apply S.near z
    intro i
    have hn := T.nested i
    exact ⟨hn.1.trans (hz i).1, (hz i).2.trans_le hn.2.2⟩

end ContinuousRectangleTilings


