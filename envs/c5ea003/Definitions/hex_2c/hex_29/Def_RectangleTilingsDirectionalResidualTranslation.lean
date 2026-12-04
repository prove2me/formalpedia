-- Prove2me | Definitions.hex_2c.hex_29.Def_RectangleTilingsDirectionalResidualTranslation
-- name    : RectangleTilingsDirectionalResidualTranslation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:08:22.19087+00:00
-- url     : https://prove2.me/theorems/2c297fae-e863-5e89-913a-122363c93598
-- title:
--   RectangleTilingsDirectionalResidualTranslation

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
import Definitions.hex_ff.hex_b6.Def_RectangleTilingsActualPacketResiduals
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Normalizing literal directional residual certificates

Translate the complete ambient box, all labelled holes and the residual
by the same vector. Every designated kind and gap is preserved. Zero
charge is preserved by the actual translation-monomial identity, allowing
physical packet certificates to enter the normalized assembly interface.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleAdmissible.translate {movie : Fin 4} {M g0 B0 G : ℕ}
    {ambient B : HalfOpenLatticeBox 4} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g0 B0 G kind) (g : Site 4) :
    DirectionalHoleAdmissible (ambient.translate g) (B.translate g) movie M g0 B0 G kind := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hi := h.nested i
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor
    · omega
    · constructor <;> omega
  · intro i
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.minimum_width i
  · cases kind <;>
      simpa only [DirectionalHoleKind.sideCondition, HalfOpenLatticeBox.translate, Pi.add_apply,
        add_sub_add_left_eq_sub] using h.side_condition
  · intro i
    have hi := h.boundary_gaps i
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub]
    exact ⟨hi.1.imp (congrArg (fun z => g i + z)) id, hi.2.imp (congrArg (fun z => g i + z)) id⟩

theorem HalfOpenLatticeBox.SeparatedBy.translate {d : ℕ} {B C : HalfOpenLatticeBox d} {G : ℤ}
    (h : B.SeparatedBy C G) (g : Site d) : (B.translate g).SeparatedBy (C.translate g) G := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega
  · refine ⟨i, Or.inr ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega

def DirectionalResidualCertificate.translate
    {P : Finset (Box 4)} {M g0 K B0 G : ℕ} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (C : DirectionalResidualCertificate P M movie g0 K B0 G ambient residual) (g : Site 4) :
    DirectionalResidualCertificate P M movie g0 K B0 G (ambient.translate g)
      (residual.image (fun z => g + z)) where
  holes := C.holes
  box h := (C.box h).translate g
  kind := C.kind
  admissible h hh := (C.admissible h hh).translate g
  separated _ hi _ hj hne := (C.separated hi hj hne).translate g
  literal_residual := by
    calc
      residual.image (fun z => g + z) =
          (ambient.finsetCells \ C.holes.biUnion (fun h => (C.box h).finsetCells)).image (fun z => g + z) :=
        congrArg (fun U : Finset (Site 4) => U.image (fun z => g + z)) C.literal_residual
      _ = _ := by
        rw [Finset.image_sdiff _ _ (fun u v h => add_left_cancel h)]
        simp_rw [HalfOpenLatticeBox.finsetCells_translate_image]
        rw [Finset.biUnion_image]
  charge_zero := by
    rw [finiteRegionCharge_translate_image, C.charge_zero, mul_zero]

end ContinuousRectangleTilings


