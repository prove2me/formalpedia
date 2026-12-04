-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniformMiddleCollectorNumerics_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:21:57.786786+00:00
-- url     : https://prove2.me/submissions/f5556d00-1dce-48f8-bac2-92d88401a950

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Theorems.hex_2c.hex_1b.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformProjectedPhaseSpine_three

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}











theorem TwoAxisCondition.reindexPalette {P : Finset (Box n)} (hP : TwoAxisCondition P) (e : Fin m ≃ Fin n) :
    TwoAxisCondition (ContinuousRectangleTilings.reindexPalette e P) := by
  intro i j hij p q hp hq
  obtain ⟨R, hR, hi, hj⟩ := hP (e i) (e j) (fun h => hij (e.injective h)) p q hp hq
  exact ⟨reindexBox e R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, hi, hj⟩













end ContinuousRectangleTilings

end

/-!
# Global medium separation of actual packet-owner fragments

Different requests use the proved sparse private palette geometry; boxes
of one request use its retained internal lane guard. Clipping to any owner
preserves the same literal `SeparatedBy G` certificate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem HalfOpenLatticeBox.SeparatedBy.weaken_gap {d : ℕ} {B C : HalfOpenLatticeBox d}
    {large small : ℤ} (h : B.SeparatedBy C large) (hg : small ≤ large) : B.SeparatedBy C small := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩







end ContinuousRectangleTilings

end

/-! The three normal-first projected palettes of one four-dimensional
movie share every original side period and the two-axis condition. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







theorem TwoAxisCondition.phaseNativePalette {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie : Fin 4) (axis : Fin 3) : TwoAxisCondition (phaseNativePalette P movie axis) :=
  (hP.deleteAxisPalette movie).reindexPalette (phaseNativeCoordinates movie axis)

theorem phaseNativePalette_period {P : Finset (Box 4)} (movie : Fin 4) (axis : Fin 3) (M : ℕ)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∀ T ∈ phaseNativePalette P movie axis, ∀ j, (T j : ℕ) ∣ M := by
  intro T hT j
  obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
  exact hM U hU (movie.succAbove (phaseNativeCoordinates movie axis j))

theorem exists_commonPositiveFinThreeThreshold (n : Fin 3 → ℕ) (h : ∀ i, 0 < n i) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, n i ≤ N := by
  have hBound (i : Fin 3) : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  exact ⟨Finset.univ.sup n, (h 0).trans_le (hBound 0), hBound⟩

end ContinuousRectangleTilings

end

/-! Uniform finite-family thresholds can be increased before choosing
geometry. Actual inputs with larger bounds imply each axis's inputs. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedPhaseInputs

variable {κ ι : Type} {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine physicalBound rodBound earlyGap : ℕ}
  {minimum minimum' : ℕ} {guard guard' width width' height height' : ℤ}

theorem mono_thresholds
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum' physicalBound rodBound earlyGap
      guard' width' height')
    (hMinimum : minimum ≤ minimum') (hGuard : guard ≤ guard') (hWidth : width ≤ width') (hHeight : height ≤ height') :
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height := by
  refine ⟨X.ambientOrder, X.lower, X.upper, X.phase, hHeight.trans X.normalRoom,
    fun j => hWidth.trans (X.transverseRoom j), X.rawNest, ?_, ?_, ?_, ?_,
    X.foreignNest, X.foreignWidth, X.foreignWalls, X.continuingSub, X.continuingPeriod,
    X.continuingPair, X.continuingCuts, X.continuingCap⟩
  · intro i j
    exact ⟨(Int.ofNat_le.mpr hMinimum).trans (X.rawSize i j).1, (X.rawSize i j).2⟩
  · intro i j
    exact ⟨(X.rawWalls i j).1.imp_right (hGuard.trans ·), (X.rawWalls i j).2.imp_right (hGuard.trans ·)⟩
  · intro i j hij
    exact (X.rawPair hij).weaken_gap hGuard
  · intro i r hr
    exact (X.rawForeign i r hr).weaken_gap hGuard

end ContinuousRectangleTilings.ProjectedPhaseInputs

end

/-! Select common early and late thresholds for all three native-first
projected palettes of a four-dimensional movie. Every returned solver is
the actual positive projected construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_uniformPhaseSpines_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
      ∀ axis : Fin 3, ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie axis) M fine minimum capMinimum
        physicalBound rodBound capDepth nativeCount foreignCount earlyGap guard width height := by
  have each (axis : Fin 3) := (hP.phaseNativePalette movie axis).exists_uniformProjectedPhaseSpine_three
  choose d hd start using each
  obtain ⟨D, hD, hDbound⟩ := exists_commonPositiveFinThreeThreshold d hd
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  have atM (axis : Fin 3) := start axis M (phaseNativePalette_period movie axis M hM) ((hDbound axis).trans hDM)
  choose minAxis hMinAxis atA using atM
  obtain ⟨minimum, hMinimum, hMinBound⟩ := exists_commonPositiveFinThreeThreshold minAxis hMinAxis
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  have atBaseline (axis : Fin 3) := atA axis a ((hMinBound axis).trans ha) haM
  choose capAxis fineAxis hCapAxis hFineAxis atFine using atBaseline
  obtain ⟨capMinimum, hCapMinimum, hCapBound⟩ := exists_commonPositiveFinThreeThreshold capAxis hCapAxis
  obtain ⟨fineMinimum, hFineMinimum, hFineBound⟩ := exists_commonPositiveFinThreeThreshold fineAxis hFineAxis
  refine ⟨capMinimum, fineMinimum, hCapMinimum, hFineMinimum, ?_⟩
  intro fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap hFine hFinePeriod
  have atSize (axis : Fin 3) := atFine axis fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap
    ((hFineBound axis).trans hFine) hFinePeriod
  choose g w h hg hw hh solve using atSize
  have hgNat (axis : Fin 3) : 0 < (g axis).toNat := by have hp := hg axis; omega
  have hwNat (axis : Fin 3) : 0 < (w axis).toNat := by have hp := hw axis; omega
  have hhNat (axis : Fin 3) : 0 < (h axis).toNat := by have hp := hh axis; omega
  obtain ⟨commonG, hCommonG, hGnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (g axis).toNat) hgNat
  obtain ⟨commonW, hCommonW, hWnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (w axis).toNat) hwNat
  obtain ⟨commonH, hCommonH, hHnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (h axis).toNat) hhNat
  have hG (axis : Fin 3) : g axis ≤ (commonG : ℤ) := by have hp := hGnat axis; omega
  have hW (axis : Fin 3) : w axis ≤ (commonW : ℤ) := by have hp := hWnat axis; omega
  have hH (axis : Fin 3) : h axis ≤ (commonH : ℤ) := by have hp := hHnat axis; omega
  refine ⟨(commonG : ℤ), (commonW : ℤ), (commonH : ℤ), Int.natCast_pos.mpr hCommonG,
    Int.natCast_pos.mpr hCommonW, Int.natCast_pos.mpr hCommonH, ?_⟩
  intro axis κ ι _ A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap hCapLo hCapHi inputs hZero
  have hCap' (b : Bool) : phaseCapSideDepth A lo hi b = 0 ∨ capAxis axis ≤ phaseCapSideDepth A lo hi b :=
    (hCap b).imp_right (fun hc => (hCapBound axis).trans hc)
  exact solve axis A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap' hCapLo hCapHi
    (inputs.mono_thresholds (hMinBound axis) (hG axis) (hW axis) (hH axis)) hZero

end ContinuousRectangleTilings

end

/-! Choose one count-late grid for every target phase, with exact divisibility
by the already selected target cell sizes. Ambient room implies every literal
phase window is long enough; no endpoint position is guessed. -/

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators

theorem exists_commonCollectorFine (M : ℕ+) (fineMinimum : ℕ)
    (cellSize : Fin 3 → ℕ) (hCell : ∀ axis, 0 < cellSize axis) :
    ∃ fine : ℕ+, fineMinimum ≤ (fine : ℕ) ∧ (M : ℕ) ∣ (fine : ℕ) ∧
      ∀ axis, cellSize axis ∣ (fine : ℕ) ∧ 4 * cellSize axis ≤ (fine : ℕ) := by
  let floor := max fineMinimum (4 * Finset.univ.sup cellSize)
  let product := (M : ℕ) * ∏ axis : Fin 3, cellSize axis
  have hProd : 0 < product := Nat.mul_pos M.pos (Finset.prod_pos (fun i _ => hCell i))
  let fine : ℕ+ := ⟨product * (floor + 1), Nat.mul_pos hProd (Nat.succ_pos _)⟩
  have hFloor : floor ≤ (fine : ℕ) :=
    (Nat.le_succ floor).trans (Nat.le_mul_of_pos_left (floor + 1) hProd)
  refine ⟨fine, (le_max_left _ _).trans hFloor, ?_, ?_⟩
  · exact (dvd_mul_right (M : ℕ) (∏ axis : Fin 3, cellSize axis)).trans
      (dvd_mul_right product (floor + 1))
  · intro axis
    have hDiv : cellSize axis ∣ ∏ j : Fin 3, cellSize j := Finset.dvd_prod_of_mem cellSize (Finset.mem_univ axis)
    have hProdDiv : cellSize axis ∣ product := hDiv.trans (dvd_mul_left _ _)
    refine ⟨hProdDiv.trans (dvd_mul_right product (floor + 1)), ?_⟩
    have hBound : cellSize axis ≤ Finset.univ.sup cellSize := Finset.le_sup (Finset.mem_univ axis)
    exact (Nat.mul_le_mul_left 4 hBound).trans ((le_max_right _ _).trans hFloor)





end ContinuousRectangleTilings

end

/-! The scalar middle-collector budget is chosen from the actual finite target
budgets before source clearances and ambient size. The raw normal cutoff and
phase pad remain early; only transverse room and the one far normal endpoint
use the late source guard. Native spine solvers are constructed uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical







theorem TwoAxisCondition.exists_uniformMiddleCollectorNumerics_four_p2mProof_656badffbcf4 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (cutoff oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ)
      (cellSize meshSize oldClear : Fin 3 → ℕ),
    (∀ axis, 0 < cellSize axis) → capMinimum ≤ pad →
    Nonempty (MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount minimum capMinimum cellSize meshSize oldClear) := by
  obtain ⟨D, hD, start⟩ := hP.exists_uniformPhaseSpines_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, baseline⟩ := start M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  obtain ⟨capMinimum, fineMinimum, hCap, hFineMin, select⟩ := baseline a ha haM
  refine ⟨capMinimum, fineMinimum, hCap, hFineMin, ?_⟩
  intro cutoff oldBound pad physicalBound rawBound physicalCount sourceCount cellSize meshSize oldClear hCell _hPad
  obtain ⟨fine, hFine, hFineM, hFineC⟩ := exists_commonCollectorFine M fineMinimum cellSize hCell
  let loss := middleCollectorLoss cutoff M fine pad
  let earlyGap := (Finset.univ.sup fun axis => 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis) + 1
  have hGap (axis : Fin 3) : 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis ≤ earlyGap :=
    (Finset.le_sup (f := fun axis => 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis)
      (Finset.mem_univ axis)).trans (Nat.le_succ _)
  obtain ⟨guard, width, normalSize, hGuard, hWidth, hNormal, solve⟩ :=
    select fine physicalBound (max (rawBound + loss + loss) oldBound) (pad + (M : ℕ)) physicalCount
      (2 * sourceCount) earlyGap hFine hFineM
  let registeredClip := Finset.univ.sup fun axis => 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis
  let registeredGap := guard.toNat + registeredClip + 1
  have hReg (axis : Fin 3) : 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis ≤ registeredClip :=
    Finset.le_sup (f := fun axis => 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis) (Finset.mem_univ axis)
  let pair := Finset.univ.sup fun axis => 6 * cellSize axis + 1 + loss + loss
  let sameFace := Finset.univ.sup fun axis =>
    6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis
  let sourceGuard := pair + sameFace + (registeredGap + loss) + (3 * (fine : ℕ) + earlyGap + loss) +
    (cutoff + 3 * (fine : ℕ)) + guard.toNat + 1
  have hPair (axis : Fin 3) : 6 * cellSize axis + 1 + loss + loss ≤ pair :=
    Finset.le_sup (f := fun axis => 6 * cellSize axis + 1 + loss + loss) (Finset.mem_univ axis)
  have hFace (axis : Fin 3) :
      6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis ≤ sameFace :=
    Finset.le_sup (f := fun axis => 6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis)
      (Finset.mem_univ axis)
  let movieMinimum := (Finset.univ.sup fun axis => 2 * meshSize axis + 6 * cellSize axis + 1) + 1
  have hMovie (axis : Fin 3) : 2 * meshSize axis + 6 * cellSize axis + 1 ≤ movieMinimum :=
    (Finset.le_sup (f := fun axis => 2 * meshSize axis + 6 * cellSize axis + 1)
      (Finset.mem_univ axis)).trans (Nat.le_succ _)
  let lateral := Finset.univ.sup fun axis => 5 * meshSize axis + 8 * cellSize axis
  have hLat (axis : Fin 3) : 5 * meshSize axis + 8 * cellSize axis ≤ lateral :=
    Finset.le_sup (f := fun axis => 5 * meshSize axis + 8 * cellSize axis) (Finset.mem_univ axis)
  let ambientMinimum := (fine : ℕ) + lateral + width.toNat + 2 * (pad + (M : ℕ)) +
    normalSize.toNat + 2 * ((M : ℕ) * (cutoff + 1)) + 1
  have hGuardCast : guard ≤ (guard.toNat : ℤ) := by omega
  have hWidthCast : width ≤ (width.toNat : ℤ) := by omega
  have hNormalCast : normalSize ≤ (normalSize.toNat : ℤ) := by omega
  refine ⟨{
    fine := fine
    loss := loss
    earlyGap := earlyGap
    registeredGap := registeredGap
    sourceGuard := sourceGuard
    movieMinimum := movieMinimum
    ambientMinimum := ambientMinimum
    guard := guard
    width := width
    normalSize := normalSize
    guard_positive := hGuard
    width_positive := hWidth
    normal_positive := hNormal
    loss_eq := rfl
    fine_period := hFineM
    fine_cell := hFineC
    gap := hGap
    registered_guard := ?_
    registered_clip := ?_
    source_positive := by dsimp only [sourceGuard]; omega
    source_pair := fun axis => by have h := hPair axis; dsimp only [sourceGuard]; omega
    source_same_face := fun axis => by have h := hFace axis; dsimp only [sourceGuard]; omega
    source_registry := by dsimp only [sourceGuard]; omega
    source_short_wall := by dsimp only [sourceGuard]; omega
    source_far := by dsimp only [sourceGuard]; omega
    source_physical := ?_
    movie_positive := by dsimp only [movieMinimum]; omega
    movie_height := hMovie
    lateral := fun axis => by have h := hLat axis; dsimp only [ambientMinimum]; omega
    fine_room := by dsimp only [ambientMinimum]; omega
    transverse_room := ?_
    normal_room := ?_
    entering_room := ?_
    cap_room := ?_
    solve := solve }⟩
  · dsimp only [registeredGap]
    push_cast only [Nat.cast_add]
    omega
  · intro axis
    have h := hReg axis
    dsimp only [registeredGap]
    omega
  · dsimp only [sourceGuard]
    push_cast only [Nat.cast_add]
    omega
  · dsimp only [ambientMinimum]
    push_cast only [Nat.cast_add]
    omega
  · dsimp only [ambientMinimum]
    have hn : 2 * (pad + (M : ℕ)) + normalSize.toNat ≤ ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    have hz : 2 * ((pad : ℤ) + (M : ℤ)) + (normalSize.toNat : ℤ) ≤ (ambientMinimum : ℤ) := by
      exact_mod_cast hn
    dsimp only [ambientMinimum] at hz
    omega
  · have hn : 2 * (pad + (M : ℕ)) + 2 * ((M : ℕ) * (cutoff + 1)) ≤ ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    exact_mod_cast hn
  · have hn : 2 * (pad + (M : ℕ)) < ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    exact_mod_cast hn

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformMiddleCollectorNumerics_four_p2mProof_656badffbcf4 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformMiddleCollectorNumerics_four_p2mProof_656badffbcf4
