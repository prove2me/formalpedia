-- Prove2me | Definitions.hex_64.hex_da.Def_RectangleTilingsSparseLineRealization
-- name    : RectangleTilingsSparseLineRealization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:59.383483+00:00
-- url     : https://prove2.me/theorems/64da8ded-c896-5ff6-afff-33d658efd727
-- title:
--   RectangleTilingsSparseLineRealization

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_ad.hex_79.Def_RectangleTilingsUniformDenseTransfer
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_75.hex_cf.Def_RectangleTilingsUniformNeutralParticleStages
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages

/-! Positive row and column relations from actual sparse boundary states. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open ProtectedRelationLayout RealizedParticleReplacement SparseContextTransport
open scoped Classical

theorem phaseRow_anchor_modEq (M : ℕ+) (axis : Fin 2) (p q : Site 2) (z : ℤ)
    (hp : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (p j) (q j)) :
    phaseRow M axis (anchorAtHeight p z) = phaseRow M axis (anchorAtHeight q z) := by
  apply phaseRow_modEq
  intro j
  exact Fin.cases (Int.ModEq.refl z) (fun k => hp k) j

theorem parkedBoundary_inventory_row {C a S g N B₀ : ℕ} {M : ℕ+} {axis : Fin 2}
    {p : Site 2} {E : PeelingOrder (Finset.univ : Finset (Offset (axisBar axis M))) (0 : Fin 2)}
    {K : ParkedTargets E p a (M : ℕ) S} {fixed : Boundary a} {base : HalfOpenLatticeBox 2}
    (G : DenseContextMovies.Geometry C E K fixed base g N B₀) (ha : 0 < a) (z : ℤ)
    (hphase : Nat.ModEq (M : ℕ) a 1) :
    (parkedBoundary E K ha (fun _ => canonicalHeight M z) (Finset.univ : Finset (Offset (axisBar axis M))).card).inventory M =
      phaseRow M axis (anchorAtHeight p z) := by
  rw [parked_inventory_eq_macro G ha, Boundary.macro_inventory]
  exact physicalRow_inventory M axis p a _ z hphase (canonicalHeight_modEq M z)

theorem exists_line_deletion_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (a g Q : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (source : Boundary a) (c : Inventory M) (axis : Fin 2) (old : Site 2) (z : ℤ),
      C ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      source.inventory M = c + phaseRow M axis (anchorAtHeight old z) →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = c ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧
        target.anchors.card + (M : ℕ) = source.anchors.card ∧ ∀ start : ℤ,
        ∃ (H : ℕ) (U : Boundary a), PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧ U.inventory M = c ∧
          ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by
  obtain ⟨Ct, _, htransfer⟩ := exists_dense_context_transfer_all_shapes_uniform_threshold hpalette
  obtain ⟨Cm, _, htransport⟩ := exists_boundary_transport_uniform_threshold hpalette
  obtain ⟨Cz, _, hzero⟩ := exists_realized_line_uniform_threshold hpalette
  obtain ⟨Cp, hprepend⟩ := exists_prepend_realizes_uniform_threshold hpalette
  let C := Ct + Cm + Cz + Cp + 1
  have hCt : Ct ≤ C := by dsimp [C]; omega
  have hCm : Cm ≤ C := by dsimp [C]; omega
  have hCz : Cz ≤ C := by dsimp [C]; omega
  have hCp : Cp ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM a g Q ha base source c axis old z hCM hCa hphase hg hCount hSparse hInv hBase
  let sizes : Box 2 := axisBar axis M
  let I : Finset (Offset sizes) := Finset.univ
  obtain ⟨E⟩ := exists_peelingOrder I (0 : Fin 2)
  let gap := relationGap Q a (M : ℕ) g
  let height : Offset sizes → ℕ := fun _ => canonicalHeight M z
  obtain ⟨Aset, hAset, hFixInv, hActInv, hFixCard, hActCard, hc, hmerge⟩ :=
    exists_boundary_inventory_split M source c (phaseRow M axis (anchorAtHeight old z)) hInv
  let active := restrictBoundary source Aset hAset
  let fixed := restrictBoundary source (source.anchors \ Aset) Finset.sdiff_subset
  have hActive : IsSparse M base gap g active := hSparse.restrict Aset hAset
  have hFixed : IsSparse M base gap g fixed := hSparse.restrict (source.anchors \ Aset) Finset.sdiff_subset
  have hFQ : fixed.anchors.card ≤ Q := (Finset.card_le_card Finset.sdiff_subset).trans hCount
  have hArow : active.anchors.card = (M : ℕ) := hActCard.trans (phaseRow_card M axis _)
  have hAP : active.anchors.card ≤ (M : ℕ) ^ 2 := by rw [hArow]; have := M.pos; nlinarith
  have hsize : ∀ j, (sizes j : ℕ) ≤ (M : ℕ) := axisBar_side_le_period M axis
  have hIP : I.card ≤ (M : ℕ) ^ 2 := occupied_card_le_period_square (M : ℕ) sizes I hsize
  have hW := workspace_uniform_bound a gap (M : ℕ) M.pos sizes (0 : Fin 2) hsize
  let T₀ := a * (M : ℕ) + max a gap + a + (M : ℕ)
  have haT : a ≤ T₀ := by dsimp [T₀]; have := hW.1; omega
  have hGap := relationGap_spec Q a (M : ℕ) g
  have hWidths := relationWidth_spec Q a (M : ℕ) g
  have hLayoutBase (j : Fin 2) : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
        relationWidth Q a (M : ℕ) g := by exact_mod_cast hWidths.1
    exact hcut.trans (hBase j)
  obtain ⟨p, K, hres, G⟩ := exists_protected_relation_layout E base C a (M : ℕ) g gap Q ((M : ℕ) ^ 2)
    T₀ (a * (M : ℕ)) fixed M.pos ha old hCM hCa hg hGap.1 hGap.2.1 hFQ hIP haT hW.1 hW.2.2 hW.2.1
    hFixed.margin hFixed.separated hLayoutBase
  have hFixH : ∀ u ∈ fixed.anchors, fixed.height u ≤ 4 * (M : ℕ) := by
    intro u hu
    have := hFixed.height u hu
    omega
  have hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ) :=
    fun _ _ => canonicalHeight_range M z
  obtain ⟨T, hTd, hTs, hTdur⟩ := htransfer M hM E K ha fixed height base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh hFixH (offset_univ_card_pos sizes)
  let parked := parkedBoundary E K ha height I.card
  have hFB : Disjoint fixed.footprints parked.footprints := G.fixed_disjoint_parkedBoundary ha height I.card
  have hTs' : T.sparse = fixed.append parked hFB := hTs
  have hParkInv : parked.inventory M = phaseRow M axis (anchorAtHeight old z) :=
    (parkedBoundary_inventory_row G ha z hphase).trans (phaseRow_anchor_modEq M axis p old z hres)
  have hABinv : active.inventory M = parked.inventory M := hActInv.trans hParkInv.symm
  have hParkHeight : ∀ u ∈ parked.anchors, (M : ℕ) ≤ parked.height u ∧ parked.height u < 2 * (M : ℕ) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    dsimp only [parked, parkedBoundary]
    rw [Boundary.ofIndexed_height]
    exact canonicalHeight_range M z
  have hParkSep : ∀ u ∈ parked.anchors, ∀ v ∈ parked.anchors, u ≠ v →
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact K.separated i j (fun he => hne (congrArg (parkingEmbedding E K ha) he))
  have hParkClear : ∀ u ∈ parked.anchors, ∀ v ∈ fixed.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  have hParkMargin : ∀ u ∈ parked.anchors, BoundaryMargin a g base u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.moving.parkedMargin i
  have hActiveClear : ∀ u ∈ active.anchors, ∀ v ∈ fixed.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    have hv' := Finset.mem_sdiff.mp hv
    have hne : u ≠ v := fun he => hv'.2 (he ▸ hu)
    exact hSparse.separated u (hAset hu) v hv'.1 hne
  have hTransportBase (j : Fin 2) : (transportWidth Q ((M : ℕ) ^ 2) a (M : ℕ) gap g : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (transportWidth Q ((M : ℕ) ^ 2) a (M : ℕ) gap g : ℤ) ≤ relationWidth Q a (M : ℕ) g := by
      exact_mod_cast hWidths.2
    exact hcut.trans (hBase j)
  have hcMacro : Disjoint fixed.footprints (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M z)).footprints := by
    rw [Boundary.macro_footprints]
    exact G.fixed_disjoint_carrier
  have hTmatch : PhaseMatched (M : ℕ) T.dense (fixed.append (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M z)) hcMacro) := by
    rw [hTd]
    exact full_dense_phase_macro (G.mono hCt) ha (canonicalHeight M z) hcMacro
  have hGeom : StageGeometry C base fixed.anchors (square a) (macroGridBox p a sizes) :=
    primitive_geometry G ha height M.pos
  have hFits : fixed.Fits base.finsetCells (4 * (M : ℕ)) :=
    fun u hu => ⟨hFixH u hu, DenseContextMovies.square_subset_of_margin (hFixed.margin u hu)⟩
  have hCardEq : fixed.anchors.card + (M : ℕ) = source.anchors.card := by
    rw [← inventory_card M source, hInv, Multiset.card_add, phaseRow_card]
    exact congrArg (fun n => n + (M : ℕ)) hFixCard
  refine ⟨fixed, hFixInv, hFixed, hCardEq, ?_⟩
  intro start
  obtain ⟨U₀, hMove, hpMove, hMoveInv, _⟩ := htransport M hM a gap g Q ((M : ℕ) ^ 2) ha base fixed active parked hc hFB
    (hCm.trans hCM) (hCm.trans hCa) ((Nat.mul_le_mul_left 6 hCm).trans hg) hGap.1 hGap.2.2 hFQ hAP
    hActive.separated hParkSep hActiveClear hParkClear hActive.margin hParkMargin hFixed.separated hFixed.margin
    (fun u hu => by have := hFixed.height u hu; omega) hActive.height hParkHeight hABinv
    (by rw [hArow]; omega) hTransportBase start
  let L := (2 * active.anchors.card) * (20 * (M : ℕ))
  have hMove' : PositiveBoundaryStage palette base.finsetCells source U₀ ∅ start L :=
    ParticleTransportStages.PositiveBoundaryStage.of_agrees hMove hmerge ⟨rfl, fun _ _ => rfl⟩
  have hpMove' : PhaseMatched (M : ℕ) U₀ T.sparse := by simpa only [hTs'] using hpMove
  have hMoveInv' : U₀.inventory M = source.inventory M := hMoveInv.trans (agrees_inventory_eq M hmerge)
  obtain ⟨_, hDeath⟩ := hzero M hM base a ha fixed axis p z T hcMacro (hGeom.mono hCz) (hCz.trans hCa) (hCz.trans hCM)
    hphase hFits hTmatch (start + (L : ℤ))
  rw [phaseRow_anchor_modEq M axis p old z hres] at hDeath
  have hML : (M : ℕ) ∣ L := dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 20) (2 * active.anchors.card)
  have hMD : (M : ℕ) ∣ T.duration + 4 * (M : ℕ) := dvd_add T.period (dvd_mul_left _ _)
  obtain ⟨hReal, hPeriod⟩ := hprepend M hM fixed source U₀ T.sparse fixed _ 0 start (hCp.trans hCa) hML hMD
    hMove' hpMove' hMoveInv' hDeath
  obtain ⟨R, hRi, hRp, hRc⟩ := hReal
  have hPos : PositiveBoundaryStage palette base.finsetCells source R.output ∅ start (L + (T.duration + 4 * (M : ℕ))) := by
    simpa only [hRi] using R.positive
  have hContext : ContextReplacement (Replacement palette M) (source.inventory M) (R.output.inventory M) := by
    simpa only [hRi] using hRc
  have hTdBound : T.duration ≤ 24 * (M : ℕ) ^ 3 := by
    rw [hTdur]
    exact movie_duration_le_period_cube (M : ℕ) I.card hIP
  have hLBound : L ≤ 40 * (M : ℕ) ^ 3 := transport_duration_le_period_cube (M : ℕ) active.anchors.card hAP
  have hDBound : T.duration + 4 * (M : ℕ) ≤ 48 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by omega
  exact ⟨_, R.output, hPos, hRp, (phase_inventory_eq M hRp).trans hFixInv, hContext, hPeriod,
    by have := M.pos; omega, transported_replacement_duration_bound (M : ℕ) L _ hLBound hDBound⟩

theorem exists_line_birth_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (a g Q : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (source : Boundary a) (c : Inventory M) (axis : Fin 2) (old : Site 2) (z : ℤ),
      C ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → source.anchors.card ≤ Q →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source → source.inventory M = c →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = c + phaseRow M axis (anchorAtHeight old z) ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧ target.anchors.card = source.anchors.card + (M : ℕ) ∧
        ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a), PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧ U.inventory M = c + phaseRow M axis (anchorAtHeight old z) ∧
          ContextReplacement (Replacement palette M) (source.inventory M) (U.inventory M) ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 88 * (M : ℕ) ^ 3 + 4 * (M : ℕ) := by
  obtain ⟨Ct, _, htransfer⟩ := exists_dense_context_transfer_all_shapes_uniform_threshold hpalette
  obtain ⟨Cz, _, hzero⟩ := exists_realized_line_uniform_threshold hpalette
  let C := Ct + Cz + 1
  have hCt : Ct ≤ C := by dsimp [C]; omega
  have hCz : Cz ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM a g Q ha base source c axis old z hCM hCa hphase hg hCount hSparse hInv hBase
  let sizes : Box 2 := axisBar axis M
  let I : Finset (Offset sizes) := Finset.univ
  obtain ⟨E⟩ := exists_peelingOrder I (0 : Fin 2)
  let gap := relationGap Q a (M : ℕ) g
  let height : Offset sizes → ℕ := fun _ => canonicalHeight M z
  have hsize : ∀ j, (sizes j : ℕ) ≤ (M : ℕ) := axisBar_side_le_period M axis
  have hIP : I.card ≤ (M : ℕ) ^ 2 := occupied_card_le_period_square (M : ℕ) sizes I hsize
  have hW := workspace_uniform_bound a gap (M : ℕ) M.pos sizes (0 : Fin 2) hsize
  let T₀ := a * (M : ℕ) + max a gap + a + (M : ℕ)
  have haT : a ≤ T₀ := by dsimp [T₀]; have := hW.1; omega
  have hGap := relationGap_spec Q a (M : ℕ) g
  have hWidths := relationWidth_spec Q a (M : ℕ) g
  have hLayoutBase (j : Fin 2) : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤
      base.upper j - base.lower j := by
    have hcut : (layoutWidth Q ((M : ℕ) ^ 2) T₀ (M : ℕ) gap g (a * (M : ℕ)) a : ℤ) ≤ relationWidth Q a (M : ℕ) g := by
      exact_mod_cast hWidths.1
    exact hcut.trans (hBase j)
  obtain ⟨p, K, hres, G⟩ := exists_protected_relation_layout E base C a (M : ℕ) g gap Q ((M : ℕ) ^ 2)
    T₀ (a * (M : ℕ)) source M.pos ha old hCM hCa hg hGap.1 hGap.2.1 hCount hIP haT hW.1 hW.2.2 hW.2.1
    hSparse.margin hSparse.separated hLayoutBase
  have hFixH : ∀ u ∈ source.anchors, source.height u ≤ 4 * (M : ℕ) := by
    intro u hu
    have := hSparse.height u hu
    omega
  have hh : ∀ o ∈ I, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ) :=
    fun _ _ => canonicalHeight_range M z
  obtain ⟨T, hTd, hTs, hTdur⟩ := htransfer M hM E K ha source height base g (Q + (M : ℕ) ^ 2 + 1)
    (a * (M : ℕ)) (G.mono hCt) (4 * (M : ℕ)) (dvd_mul_left _ _) le_rfl hh hFixH (offset_univ_card_pos sizes)
  let parked := parkedBoundary E K ha height I.card
  have hFB : Disjoint source.footprints parked.footprints := G.fixed_disjoint_parkedBoundary ha height I.card
  have hTs' : T.sparse = source.append parked hFB := hTs
  have hParkInv : parked.inventory M = phaseRow M axis (anchorAtHeight old z) :=
    (parkedBoundary_inventory_row G ha z hphase).trans (phaseRow_anchor_modEq M axis p old z hres)
  have hTargetInv : T.sparse.inventory M = c + phaseRow M axis (anchorAtHeight old z) := by
    rw [hTs', Boundary.append_inventory source parked ha M hFB, hParkInv, hInv]
  have hCross : ∀ u ∈ parked.anchors, ∀ v ∈ source.anchors,
      (square a u).SeparatedBy (square a v) (gap : ℤ) := by
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact G.parkingSeparated i v hv
  have hTargetSparse : IsSparse M base gap g T.sparse := by
    rw [hTs']
    exact hSparse.append (parked_sparse G ha height hh) hFB hCross
  have hParkCard : parked.anchors.card = I.card := by
    change ((parkedIndices I I.card).map _).card = I.card
    rw [Finset.card_map, parkedIndices_card _ le_rfl]
  have hIcard : I.card = (M : ℕ) := by
    have heq := congrArg (Multiset.card) hParkInv
    rw [inventory_card, phaseRow_card, hParkCard] at heq
    exact heq
  have hTargetCard : T.sparse.anchors.card = source.anchors.card + (M : ℕ) := by
    rw [hTs']
    change (source.anchors ∪ parked.anchors).card = source.anchors.card + (M : ℕ)
    rw [Finset.card_union_of_disjoint (source.anchor_disjoint parked ha hFB), hParkCard, hIcard]
  have hcMacro : Disjoint source.footprints (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M z)).footprints := by
    rw [Boundary.macro_footprints]
    exact G.fixed_disjoint_carrier
  have hTmatch : PhaseMatched (M : ℕ) T.dense (source.append (Boundary.ofMacroGrid p a ha sizes (canonicalHeight M z)) hcMacro) := by
    rw [hTd]
    exact full_dense_phase_macro (G.mono hCt) ha (canonicalHeight M z) hcMacro
  have hGeom : StageGeometry C base source.anchors (square a) (macroGridBox p a sizes) :=
    primitive_geometry G ha height M.pos
  have hFits : source.Fits base.finsetCells (4 * (M : ℕ)) :=
    fun u hu => ⟨hFixH u hu, DenseContextMovies.square_subset_of_margin (hSparse.margin u hu)⟩
  refine ⟨T.sparse, hTargetInv, hTargetSparse, hTargetCard, ?_⟩
  intro start
  obtain ⟨hBirth, _⟩ := hzero M hM base a ha source axis p z T hcMacro (hGeom.mono hCz) (hCz.trans hCa) (hCz.trans hCM)
    hphase hFits hTmatch start
  rw [phaseRow_anchor_modEq M axis p old z hres] at hBirth
  obtain ⟨R, hRi, hRp, hRc⟩ := hBirth
  have hPos : PositiveBoundaryStage palette base.finsetCells source R.output ∅ start (4 * (M : ℕ) + T.duration) := by
    simpa only [hRi] using R.positive
  have hContext : ContextReplacement (Replacement palette M) (source.inventory M) (R.output.inventory M) := by
    simpa only [hRi] using hRc
  have hTdBound : T.duration ≤ 24 * (M : ℕ) ^ 3 := by rw [hTdur]; exact movie_duration_le_period_cube _ _ hIP
  exact ⟨_, R.output, hPos, hRp, (phase_inventory_eq M hRp).trans hTargetInv, hContext,
    dvd_add (dvd_mul_left _ _) T.period, by have := M.pos; omega, by omega⟩


end ContinuousRectangleTilings.SparseRelationRealization


