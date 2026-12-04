-- Prove2me | solution 1 for ContinuousRectangleTilings.RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:55:04.566749+00:00
-- url     : https://prove2.me/submissions/d4732db7-83ad-4281-ab99-a290fca095a4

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Theorems.hex_0f.hex_87.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_exists_nativeFullPhaseEnclosure

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes









theorem hull_nested (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : 0 < a) (hT : T.IsNestedIn B) (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1) : (hull a T q y).IsNestedIn B := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  intro j
  fin_cases j
  · change B.lower 0 ≤ min (T.lower 0) (q 0) ∧
      min (T.lower 0) (q 0) ≤ max (T.upper 0) (q 0 + a) ∧ max (T.upper 0) (q 0 + a) ≤ B.upper 0
    refine ⟨le_min (hT 0).1 (hQ 0).1, ?_, max_le (hT 0).2.2 (hQ 0).2⟩
    exact (min_le_left _ _).trans ((hT 0).2.1.trans (le_max_left _ _))
  · change B.lower 1 ≤ min (min (T.lower 1) (q 1)) y ∧
      min (min (T.lower 1) (q 1)) y ≤ max (max (T.upper 1) (q 1 + a)) (y + a) ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ B.upper 1
    refine ⟨le_min (le_min (hT 1).1 (hQ 1).1) hy.1, ?_,
      max_le (max_le (hT 1).2.2 (hQ 1).2) hy.2⟩
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((hT 1).2.1.trans ((le_max_left _ _).trans (le_max_left _ _))))

































theorem hull_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ j, T.lower j - (D + R) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ T.upper j + (D + R) := by
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have hf0 := hFat 0
  have hf1 := hFat 1
  intro j
  fin_cases j
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ min (min (T.lower 1) (q 1)) y ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (le_min (by omega) (by omega)) (by omega),
      max_le (max_le (by omega) (by omega)) (by omega)⟩



end ContinuousRectangleTilings.TerminalEscapes

end

/-! Discover all movie-slice paths and uniform counts from selected placements. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement





variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.radiusNat_cast
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    (selectedRadiusNat N K M width a gap margin : ℤ) = radius N K M width a gap margin := by
  have hc : ((reach N M a a gap).toNat : ℤ) = reach N M a a gap :=
    Int.toNat_of_nonneg (reach_nonneg _ _ _ _ _ h.periodPositive)
  simp only [selectedRadiusNat, Nat.cast_add, hc, radius]







end ContinuousRectangleTilings.PrivateWrapper

end

/-! Literal cap intersections of selected whole stationary fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

variable {κ : Type} {mesh bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)

include G

theorem RawWholeFingerGeometry.source_height_cast (i : κ) :
    (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (G.inside i 0).2.1)









end ContinuousRectangleTilings

end

/-! Actual first native producers inherit arbitrarily strong later guards
from the original physical spacing. Their local escape gap stays fixed;
no later radius is fed back into that first gap or producer width. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.nativeProducer_room_expansion :
    let radius := RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    ∀ i j, (wholeNativeEnclosure mesh room q y i).upper j - (room i).upper j ≤ radius ∧
      (room i).lower j - (wholeNativeEnclosure mesh room q y i).lower j ≤ radius := by
  intro radius i j
  have hRadius : 0 ≤ radius := by
    change 0 ≤ RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    rw [← S.radiusNat_cast]
    exact Int.natCast_nonneg _
  refine Fin.cases ?_ (fun k => ?_) j
  · change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) - (room i).upper 0 ≤ radius ∧
      (room i).lower 0 - nativeRoomStart room i ≤ radius
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    constructor <;> omega
  · have hb := hull_local_bound mesh (nativeRoomBase room i) (q i) (y i)
      ((PrivateColumnPlacement.lookupWidth N (N + K) mesh (wholeFingerWidth bound mesh capDepth) mesh gap : ℤ) + margin)
      (reach N mesh mesh mesh gap) (by positivity) (reach_nonneg _ _ _ _ _ mesh.pos)
      (S.sourceFat i) (fun j => (S.native.columns i (Finset.mem_univ _) j).2.2.1)
      (S.native.escape.near i (Finset.mem_univ _)) k
    change (hull mesh (nativeRoomBase room i) (q i) (y i)).upper k - (room i).upper k.succ ≤ radius ∧
      (room i).lower k.succ - (hull mesh (nativeRoomBase room i) (q i) (y i)).lower k ≤ radius
    dsimp only [nativeRoomBase, RodPrivateColumns.transverse] at hb ⊢
    dsimp only [radius, RodTerminalEscapes.radius]
    omega

theorem RawWholeFingerGeometry.nativeProducer_physical_expansion :
    let expansion := 3 * (wholeFingerExpansion mesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    ∀ i j, (wholeNativeEnclosure mesh room q y i).upper j - (physical i).upper j ≤ expansion ∧
      (physical i).lower j - (wholeNativeEnclosure mesh room q y i).lower j ≤ expansion := by
  intro expansion i j
  have hr := G.nativeProducer_room_expansion S i j
  have hp := G.expansion i j
  dsimp only [expansion]
  omega





end ContinuousRectangleTilings

end

/-! The actual selected first native producers supply the cap enclosure
geometry. Cap-contact pairs really share a normal lattice layer, so
their original physical separation projects to the lateral plane. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours





theorem PrivateWrapper.SelectedPlacement.native_hull_nested {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY) (ha : 0 < a) (i : κ) :
    (hull a (T i) (q i) (y i)).IsNestedIn B := by
  apply hull_nested a (T i) B (q i) (y i) ha (S.sourceInside i)
  · intro j
    have hh := S.native.columns i (Finset.mem_univ _) j
    omega
  · exact S.native.escape.inside i (Finset.mem_univ _) 1 1

section Selected

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.physical_nested_native_hull (i : κ) :
    (RodPrivateColumns.transverse (physical i)).IsNestedIn
      (hull mesh (nativeRoomBase room i) (q i) (y i)) := by
  intro j
  have hp := G.contains i j.succ
  have ht := (S.sourceInside i j).2.1
  fin_cases j <;> dsimp [RodPrivateColumns.transverse, hull, nativeRoomBase] at hp ht ⊢ <;> omega



end Selected

end ContinuousRectangleTilings

end

/-! Choose a full native producer around the actual first path, using the
same lateral phase as the cap partition and later collector. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures_p2mProof_b93bcb91c40b
    {κ ι : Type} [Fintype κ] {firstMesh : ℕ+} {bound capDepth period : ℕ} {A : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
      N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY)
    (lateralPhase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) :
    let H := wholeNativeEnclosure firstMesh room q y
    let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
    let total := expansion + ((pad + mesh : ℕ) : ℤ)
    (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
    (∀ i j, j ≠ (0 : Fin 3) →
      ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
      ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
    ∃ (E : κ → HalfOpenLatticeBox 3) (corner : κ → Fin 2 → Bool),
      (∀ i, (physical i).IsNestedIn (H i) ∧ (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
      (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
      (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
      (∀ i (j : Fin 2), let k := j.succ
        (((E i).lower k = (H i).lower k ∧ (H i).lower k = A.lower k) ∨ (pad : ℤ) ≤ (H i).lower k - (E i).lower k) ∧
        (((E i).upper k = (H i).upper k ∧ (H i).upper k = A.upper k) ∨ (pad : ℤ) ≤ (E i).upper k - (H i).upper k) ∧
        ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
        ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
        (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (if corner i j then (E i).lower k + (pad : ℤ) ≤ (H i).lower k
          else (H i).upper k + (pad : ℤ) ≤ (E i).upper k) ∧
        (H i).upper k - (H i).lower k + (pad : ℤ) ≤ (E i).upper k - (E i).lower k) := by
  intro H expansion total hAmbient hWall
  have hEnd (i : κ) : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  have hEH (i : κ) : (H i).lower 0 = (room i).lower 0 ∧ (H i).upper 0 = (room i).upper 0 := ⟨rfl, hEnd i⟩
  have hInside (i : κ) : (H i).IsNestedIn A := by
    intro j
    refine Fin.cases ?_ (fun j => S.native_hull_nested firstMesh.pos i j) j
    rw [(hEH i).1, (hEH i).2]
    exact G.inside i 0
  have hSource (i : κ) : (physical i).IsNestedIn (H i) := by
    intro j
    refine Fin.cases ?_ (fun j => G.physical_nested_native_hull S i j) j
    rw [(hEH i).1, (hEH i).2]
    exact G.contains i 0
  have hExpand (i : κ) (j : Fin 3) : (H i).upper j - (physical i).upper j ≤ expansion ∧
      (physical i).lower j - (H i).lower j ≤ expansion := G.nativeProducer_physical_expansion S i j
  have hL (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      (H i).lower j ≠ A.lower j ∨ (H i).upper j ≠ A.upper j := by
    by_contra hn
    push Not at hn
    have h := hExpand i j
    have hA := hAmbient j hj
    have hb := hBound i j
    omega
  have hGuard (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      ((H i).lower j = A.lower j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ (H i).lower j - A.lower j) ∧
      ((H i).upper j = A.upper j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ A.upper j - (H i).upper j) := by
    have h := hExpand i j
    have hl := hInside i j
    have hs := hSource i j
    have hw := hWall i j hj
    dsimp only [total] at hw
    push_cast at hw ⊢
    exact ⟨hw.1.imp (by intro he; omega) (by intro he; omega),
      hw.2.imp (by intro he; omega) (by intro he; omega)⟩
  choose E corner hOld hIn hE0 hE1 hGrowth hData using fun i =>
    A.exists_nativeFullPhaseEnclosure (H i) lateralPhase mesh pad rim hMesh hPad hRim (hInside i) (hL i) (hGuard i)
  refine ⟨E, corner, (fun i => ⟨hSource i, hOld i, hIn i⟩),
    (fun i => ⟨(hE0 i).trans (hEH i).1, (hE1 i).trans (hEH i).2⟩), ?_, ?_⟩
  · intro i j
    have h := hExpand i j
    have he := hGrowth i j
    dsimp only [total]
    omega
  · intro i j k
    obtain ⟨hLo, hHi, hlo, hhi, hCL, hCU, hC, hW⟩ := hData i j
    exact ⟨(by split at hLo <;> rename_i hs <;> first | exact Or.inl ⟨hLo, hs⟩ | exact Or.inr hLo),
      (by split at hHi <;> rename_i hs <;> first | exact Or.inl ⟨hHi, hs⟩ | exact Or.inr hHi),
      hlo, hhi, hCL, hCU, hC, hW⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures_p2mProof_b93bcb91c40b := @ContinuousRectangleTilings.RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures_p2mProof_b93bcb91c40b
