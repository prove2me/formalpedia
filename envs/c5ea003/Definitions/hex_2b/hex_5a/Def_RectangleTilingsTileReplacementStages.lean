-- Prove2me | Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
-- name    : RectangleTilingsTileReplacementStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:34.10533+00:00
-- url     : https://prove2.me/theorems/2b5a0b19-7286-596c-b7e5-2245173c19bb
-- title:
--   RectangleTilingsTileReplacementStages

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
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_98.hex_66.Def_RectangleTilingsParticleUpdates
import Definitions.hex_a2.hex_b0.Def_RectangleTilingsParticleStages
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge

/-!
# Positive realization of tile-packet replacements

Both orientations of an original tile relation are implemented as
upward moves. The reverse residue operation fills the remaining part
of the common period. The input and output are actual disjoint
macro-particle arrays in the same carrier.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open SparseDetourStages

def canonicalHeight (M : ℕ+) (z : ℤ) : ℕ := (M : ℕ) + (phase M z).val

theorem canonicalHeight_range (M : ℕ+) (z : ℤ) :
    (M : ℕ) ≤ canonicalHeight M z ∧ canonicalHeight M z < 2 * (M : ℕ) := by
  have hz := (phase M z).isLt
  unfold canonicalHeight
  omega

theorem canonicalHeight_modEq (M : ℕ+) (z : ℤ) :
    (canonicalHeight M z : ℤ) ≡ z [ZMOD (M : ℕ)] := by
  have hm : ((M : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℕ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa only [canonicalHeight, Nat.cast_add, zero_add] using
    hm.add ((modEq_phase M z).symm)

def physicalTilePacketInventory (M : ℕ+) (R : Box 3) (p : Site 2) (a h : ℕ) : Inventory M :=
  placedInventory M (Finset.univ : Finset (Offset (tailBox R)))
    (fun o => ⟨macroCellAnchor p a o, h⟩)

theorem physicalTilePacketInventory_of_modEq (M : ℕ+) (R : Box 3) (p : Site 2) (a h : ℕ)
    (ha : Nat.ModEq (M : ℕ) a 1) (z : ℤ) (hz : (h : ℤ) ≡ z [ZMOD (M : ℕ)]) :
    physicalTilePacketInventory M R p a h = tilePacket M R p z :=
  placed_updatePacket_inventory M R p a h ha z hz

/-- A source tile-packet replacement has a positive period-aligned stage
in either orientation. Both stages use the same geometric packet carrier
and reserve the same stationary obstacles. -/
theorem exists_tileReplacementStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (R : ↥P) (p : Site 2) (a : ℕ) (start z : ℤ),
      let F := updatePacketFootprint R.val a p
      let H := 4 * (M : ℕ)
      let n := (R.val 0 : ℕ)
      let kept := T.biUnion fun t => (stationary t).finsetCells
      let update (b c : ℕ) :=
        FiniteRegionTiling P (region base.finsetCells kept F.finsetCells F.finsetCells start H b (H - c))
      StageGeometry C base T stationary F → C ≤ a → Nat.ModEq (M : ℕ) a 1 →
      (∃ b c : ℕ, (M : ℕ) ≤ b ∧ b ≤ c ∧ c < 3 * (M : ℕ) ∧
        physicalTilePacketInventory M R.val p a b = tilePacket M R.val p z ∧
        physicalTilePacketInventory M R.val p a c = tilePacket M R.val p (z + (n : ℤ)) ∧
        update b c) ∧
      (∃ b c : ℕ, (M : ℕ) ≤ b ∧ b ≤ c ∧ c < 3 * (M : ℕ) ∧
        physicalTilePacketInventory M R.val p a b = tilePacket M R.val p (z + (n : ℤ)) ∧
        physicalTilePacketInventory M R.val p a c = tilePacket M R.val p z ∧
        update b c) := by
  obtain ⟨C, hC, hfill⟩ := exists_fixedFootprintStage_threshold hP M hM
  refine ⟨C, hC, ?_⟩
  intro ι base T stationary R p a start z
  dsimp only
  intro hG hCa ha
  let n : ℕ := R.val 0
  let F := updatePacketFootprint R.val a p
  have hn : n ∣ (M : ℕ) := hM R.val R.property 0
  have hnM : n ≤ (M : ℕ) := Nat.le_of_dvd M.pos hn
  have hwidth : ∀ i, (C : ℤ) ≤ F.upper i - F.lower i := by
    intro i
    exact (Int.ofNat_le.mpr hCa).trans (macroGrid_thick p a (tailBox R.val) i)
  have hstage (b L : ℕ) (hb : b + L ≤ 4 * (M : ℕ)) (hL : n ∣ L) :
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        F.finsetCells F.finsetCells start (4 * (M : ℕ)) b (4 * (M : ℕ) - (b + L))) := by
    apply hfill base F T stationary start (4 * (M : ℕ)) b (b + L) hG hwidth
      (dvd_mul_left _ _) (Nat.le_add_right b L) hb
    rw [Nat.add_sub_cancel_left]
    exact updatePacket_block_positive R a p _ L hL
  have hforward : (canonicalHeight M z + n : ℕ) < 3 * (M : ℕ) := by
    have h := (canonicalHeight_range M z).2
    omega
  have hzf : ((canonicalHeight M z + n : ℕ) : ℤ) ≡ z + (n : ℤ) [ZMOD (M : ℕ)] := by
    exact_mod_cast (canonicalHeight_modEq M z).add (Int.ModEq.refl (n : ℤ))
  let later := z + (n : ℤ)
  let reverseLen := (M : ℕ) - n
  have hreverse : (canonicalHeight M later + reverseLen : ℕ) < 3 * (M : ℕ) := by
    have h := (canonicalHeight_range M later).2
    dsimp [reverseLen]
    omega
  have hzr : ((canonicalHeight M later + reverseLen : ℕ) : ℤ) ≡ z [ZMOD (M : ℕ)] := by
    have hz := (canonicalHeight_modEq M later).add (Int.ModEq.refl (reverseLen : ℤ))
    rw [← Nat.cast_add] at hz
    have he : later + (reverseLen : ℤ) = z + ((M : ℕ) : ℤ) := by
      dsimp [later, reverseLen]
      rw [Nat.cast_sub hnM]
      ring
    rw [he] at hz
    have hm : ((M : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℕ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    exact hz.trans (by simpa only [add_zero] using (Int.ModEq.refl z).add hm)
  refine ⟨⟨canonicalHeight M z, canonicalHeight M z + n, (canonicalHeight_range M z).1,
      Nat.le_add_right _ _, hforward, physicalTilePacketInventory_of_modEq M R.val p a _ ha _ ?_,
      physicalTilePacketInventory_of_modEq M R.val p a _ ha _ hzf, hstage _ n (by omega) (dvd_refl _)⟩,
    ⟨canonicalHeight M later, canonicalHeight M later + reverseLen, (canonicalHeight_range M later).1,
      Nat.le_add_right _ _, hreverse, physicalTilePacketInventory_of_modEq M R.val p a _ ha _ ?_,
      physicalTilePacketInventory_of_modEq M R.val p a _ ha _ hzr,
      hstage _ reverseLen (by omega) (ParticleUpdates.reverse_length_dvd _ _ hn)⟩⟩
  · exact canonicalHeight_modEq M z
  · exact canonicalHeight_modEq M later

end ContinuousRectangleTilings.TypedParticle


