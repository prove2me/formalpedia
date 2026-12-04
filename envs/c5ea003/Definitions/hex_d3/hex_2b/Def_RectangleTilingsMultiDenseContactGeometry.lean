-- Prove2me | Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
-- name    : RectangleTilingsMultiDenseContactGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:43.37648+00:00
-- url     : https://prove2.me/theorems/d32b0114-bdc2-5a4d-b4cc-5753ec4e2037
-- title:
--   RectangleTilingsMultiDenseContactGeometry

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
import Definitions.hex_2f.hex_f6.Def_RectangleTilingsMultiDenseCarrierGeometry
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking

/-! Ambient face and corner contacts in complete multi-carrier movies. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open RealizedParticleReplacement MultiDenseContextMovies ParticleParking
open scoped Classical

/-- Literal nesting and the exact thick-or-contact endpoint gaps. -/
structure AmbientContact (C : ℕ) (base B : HalfOpenLatticeBox 2) : Prop where
  nested : B.IsNestedIn base
  lowerGap : ∀ j, B.lower j = base.lower j ∨ (C : ℤ) ≤ B.lower j - base.lower j
  upperGap : ∀ j, B.upper j = base.upper j ∨ (C : ℤ) ≤ base.upper j - B.upper j

theorem AmbientContact.of_margin {C : ℕ} {base B : HalfOpenLatticeBox 2}
    (h : BoxMargin C base B) (ho : ∀ j, B.lower j ≤ B.upper j) : AmbientContact C base B := by
  refine ⟨h.nested ho, ?_, ?_⟩
  · intro j; right; have := (h j).1; omega
  · intro j; right; have := (h j).2; omega

theorem stageGeometry_of_owner_contacts {N C : ℕ} {ι : Type} (base : HalfOpenLatticeBox 2)
    (work : Fin N → HalfOpenLatticeBox 2) (t : Fin N) (I : Finset ι)
    (box : ι → HalfOpenLatticeBox 2) (owner : ι → Fin N)
    (hb : ∀ k, (C : ℤ) ≤ base.upper k - base.lower k)
    (hw : ∀ j, AmbientContact C base (work j))
    (hs : ∀ i j, i ≠ j → (work i).SeparatedBy (work j) (6 * (C : ℤ)))
    (hne : ∀ i ∈ I, owner i ≠ t)
    (hn : ∀ i ∈ I, (box i).IsNestedIn (work (owner i)))
    (hc : ∀ i ∈ I, AmbientContact C base (box i))
    (hthick : ∀ i ∈ I, ∀ k, (C : ℤ) ≤ (box i).upper k - (box i).lower k)
    (hinside : ∀ i ∈ I, ∀ j ∈ I, owner i = owner j → i ≠ j →
      (box i).SeparatedBy (box j) (6 * (C : ℤ))) : StageGeometry C base I box (work t) := by
  refine ⟨hb, ?_, hthick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag with
    | none => exact (hw t).nested
    | some i => exact (hc i (by simpa [holeTags] using ht)).nested
  · intro tag ht k
    cases tag with
    | none => exact (hw t).lowerGap k
    | some i => exact (hc i (by simpa [holeTags] using ht)).lowerGap k
  · intro tag ht k
    cases tag with
    | none => exact (hw t).upperGap k
    | some i => exact (hc i (by simpa [holeTags] using ht)).upperGap k
  · intro tag ht other ho hno
    cases tag with
    | none =>
      cases other with
      | none => exact (hno rfl).elim
      | some j =>
        have hj : j ∈ I := by simpa [holeTags] using ho
        exact separated_subboxes (hs t (owner j) (hne j hj).symm)
          (fun k => ⟨le_rfl, ((hw t).nested k).2.1, le_rfl⟩) (hn j hj)
    | some i =>
      have hi : i ∈ I := by simpa [holeTags] using ht
      cases other with
      | none => exact separated_subboxes (hs (owner i) t (hne i hi)) (hn i hi) (fun k => ⟨le_rfl, ((hw t).nested k).2.1, le_rfl⟩)
      | some j =>
        have hj : j ∈ I := by simpa [holeTags] using ho
        by_cases he : owner i = owner j
        · exact hinside i hi j hj he (fun he' => hno (congrArg some he'))
        · exact separated_subboxes (hs (owner i) (owner j) he) (hn i hi) (hn j hj)

theorem waiting_stageGeometry_contacts {P : Finset (Box 3)} {M : ℕ+} {a N C : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
    (base : HalfOpenLatticeBox 2) (origin : Fin N → Site 2) (sizes : Fin N → Box 2)
    (hCa : C ≤ a) (hb : ∀ k, (C : ℤ) ≤ base.upper k - base.lower k)
    (hw : ∀ j, AmbientContact C base (work j))
    (hs : ∀ i j, i ≠ j → (work i).SeparatedBy (work j) (6 * (C : ℤ)))
    (hdense : ∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j))
    (hpark : ∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j))
    (hdenseContact : ∀ j, AmbientContact C base (macroGridBox (origin j) a (sizes j)))
    (hparkContact : ∀ j u, u ∈ (T j).sparse.anchors → AmbientContact C base (square a u))
    (hparkSep : ∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ))) (t : Fin N) :
    StageGeometry C base (waitingIndex T t)
      (fun x => macroGridBox (waitingOrigin origin x) a (waitingSizes sizes x)) (work t) := by
  have hCa' : (C : ℤ) ≤ a := by exact_mod_cast hCa
  apply stageGeometry_of_owner_contacts base work t (waitingIndex T t)
    (fun x => macroGridBox (waitingOrigin origin x) a (waitingSizes sizes x)) Sigma.fst hb hw hs
  · intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).1).1
  · rintro ⟨j, tag⟩ hj
    cases tag with
    | none => exact hdense j
    | some u =>
      change (macroGridBox u a (fun _ => 1)).IsNestedIn (work j)
      rw [unit_macro_box]
      exact hpark j u ((mem_waitingIndex_some T t j u).mp hj).2.2
  · rintro ⟨j, tag⟩ hj
    cases tag with
    | none => exact hdenseContact j
    | some u =>
      change AmbientContact C base (macroGridBox u a (fun _ => 1))
      rw [unit_macro_box]
      exact hparkContact j u ((mem_waitingIndex_some T t j u).mp hj).2.2
  · rintro ⟨j, tag⟩ _ k
    cases tag with
    | none => exact hCa'.trans (macroGrid_thick (origin j) a (sizes j) k)
    | some u =>
      change (C : ℤ) ≤ (macroGridBox u a (fun _ => 1)).upper k - (macroGridBox u a (fun _ => 1)).lower k
      rw [unit_macro_box]
      change (C : ℤ) ≤ u k + (a : ℤ) - u k
      omega
  · rintro ⟨i, tag⟩ hi ⟨j, tag'⟩ hj he hne
    change i = j at he
    subst j
    cases tag with
    | none =>
      cases tag' with
      | none => exact (hne rfl).elim
      | some v => exact (((mem_waitingIndex_none T t i).mp hi).2 ((mem_waitingIndex_some T t i v).mp hj).2.1).elim
    | some u =>
      cases tag' with
      | none => exact (((mem_waitingIndex_none T t i).mp hj).2 ((mem_waitingIndex_some T t i u).mp hi).2.1).elim
      | some v =>
        change (macroGridBox u a (fun _ => 1)).SeparatedBy (macroGridBox v a (fun _ => 1)) (6 * (C : ℤ))
        rw [unit_macro_box, unit_macro_box]
        exact hparkSep i u ((mem_waitingIndex_some T t i u).mp hi).2.2 v
          ((mem_waitingIndex_some T t i v).mp hj).2.2 (fun huv => hne (congrArg (fun w => (⟨i, some w⟩ : WaitingIndex N)) huv))


theorem exists_multi_disperse_contacts_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
      (S B H₀ D : ℕ), 0 < N → C ≤ a → 6 * C ≤ S →
      (∀ k, (C : ℤ) ≤ base.upper k - base.lower k) →
      (∀ j, AmbientContact C base (work j)) →
      (∀ j, AmbientContact C base (macroGridBox (origin j) a (sizes j))) →
      (∀ j u, u ∈ (T j).sparse.anchors → AmbientContact C base (square a u)) →
      (∀ i j, i ≠ j → (work i).SeparatedBy (work j) (S : ℤ)) →
      (∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
        (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells)) →
      (∀ j, (T j).sparse.anchors.card ≤ B) →
      (∀ j u, (u ∈ (T j).dense.anchors → (T j).dense.height u ≤ H₀) ∧
        (u ∈ (T j).sparse.anchors → (T j).sparse.height u ≤ H₀)) →
      (∀ j, H₀ ≤ (T j).duration) → (∀ j, 0 < (T j).duration ∧ (T j).duration ≤ D) →
      (∀ t, (waitingIndex T t).card ≤ N * (B + 1)) ∧
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨C, hC, hchain⟩ := exists_multi_disperse_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N a ha base work T origin sizes occupied S B H₀ D hN hCa hCS hBase hWorkContact hDenseContact hParkContact hs hdense hpark hparkSep hfoot hcard hheight hH₀ hD
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  have hs' (i j : Fin N) (hne : i ≠ j) : (work i).SeparatedBy (work j) (6 * (C : ℤ)) :=
    (hs i j hne).lower_gap hCS'
  have hp' (j : Fin N) (u : Site 2) (hu : u ∈ (T j).sparse.anchors)
      (v : Site 2) (hv : v ∈ (T j).sparse.anchors) (hne : u ≠ v) :
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ)) := (hparkSep j u hu v hv hne).lower_gap hCS'
  refine ⟨fun t => waitingIndex_card_le T t B hcard, ?_⟩
  apply hchain M hM a ha base work T (waitingIndex T)
    (fun _ => waitingOrigin origin) (fun _ => waitingSizes sizes) (fun _ => waitingOccupied sizes occupied) D hN hCa
  · intro i _ j _ hne
    exact (hs' i j hne).disjoint_finsetCells (by positivity)
  · exact waiting_stageGeometry_contacts T base origin sizes hCa hBase hWorkContact hs' hdense hpark hDenseContact hParkContact hp'
  · intro j k
    have hn := hdense j k
    have hw := macroGrid_thick (origin j) a (sizes j) k
    have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
    omega
  · exact waiting_footprints T origin sizes occupied ha hfoot
  · intro t j _ u hu
    by_cases hj : j.val < t.val
    · simp only [stagePacket, if_pos hj] at hu ⊢
      exact ((hheight j u).2 hu).trans (hH₀ t)
    · simp only [stagePacket, if_neg hj] at hu ⊢
      exact ((hheight j u).1 hu).trans (hH₀ t)
  · exact hD


theorem exists_multi_gather_contacts_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
      (S B H₀ D : ℕ), 0 < N → C ≤ a → 6 * C ≤ S →
      (∀ k, (C : ℤ) ≤ base.upper k - base.lower k) →
      (∀ j, AmbientContact C base (work j)) →
      (∀ j, AmbientContact C base (macroGridBox (origin j) a (sizes j))) →
      (∀ j u, u ∈ (T j).sparse.anchors → AmbientContact C base (square a u)) →
      (∀ i j, i ≠ j → (work i).SeparatedBy (work j) (S : ℤ)) →
      (∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
        (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells)) →
      (∀ j, (T j).sparse.anchors.card ≤ B) →
      (∀ j u, (u ∈ (T j).dense.anchors → (T j).dense.height u ≤ H₀) ∧
        (u ∈ (T j).sparse.anchors → (T j).sparse.height u ≤ H₀)) →
      (∀ j, H₀ ≤ (T j).duration) → (∀ j, 0 < (T j).duration ∧ (T j).duration ≤ D) →
      (∀ t : Fin N, (waitingIndex (fun j => T j.rev) t.rev).card ≤ N * (B + 1)) ∧
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨C, hC, hchain⟩ := exists_multi_gather_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N a ha base work T origin sizes occupied S B H₀ D hN hCa hCS hBase hWorkContact hDenseContact hParkContact hs hdense hpark hparkSep hfoot hcard hheight hH₀ hD
  let mirror : ∀ j : Fin N, BoundaryTransfer P M (a := a) (work j.rev).finsetCells := fun j => T j.rev
  let mo := fun j : Fin N => origin j.rev
  let ms := fun j : Fin N => sizes j.rev
  let mi := fun j : Fin N => occupied j.rev
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  have hs' (i j : Fin N) (hne : i ≠ j) : (work i).SeparatedBy (work j) (6 * (C : ℤ)) :=
    (hs i j hne).lower_gap hCS'
  have hp' (j : Fin N) (u : Site 2) (hu : u ∈ (T j).sparse.anchors)
      (v : Site 2) (hv : v ∈ (T j).sparse.anchors) (hne : u ≠ v) :
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ)) := (hparkSep j u hu v hv hne).lower_gap hCS'
  have hmsep (i j : Fin N) (hne : i ≠ j) :
      (work i.rev).SeparatedBy (work j.rev) (6 * (C : ℤ)) :=
    hs' i.rev j.rev (fun he => hne (by simpa using congrArg Fin.rev he))
  have hgeometry (t : Fin N) : StageGeometry C base (waitingIndex mirror t.rev)
      (fun x => macroGridBox (waitingOrigin mo x) a (waitingSizes ms x)) (work t) := by
    have hg := waiting_stageGeometry_contacts mirror base mo ms hCa hBase (fun j => hWorkContact j.rev) hmsep
      (fun j => hdense j.rev) (fun j u hu => hpark j.rev u hu)
      (fun j => hDenseContact j.rev) (fun j u hu => hParkContact j.rev u hu)
      (fun j u hu v hv hne => hp' j.rev u hu v hv hne) t.rev
    simpa only [Fin.rev_rev] using hg
  refine ⟨fun t : Fin N => waitingIndex_card_le mirror t.rev B (fun j => hcard j.rev), ?_⟩
  apply hchain M hM a ha base work T (fun t => waitingIndex mirror t.rev)
    (fun _ => waitingOrigin mo) (fun _ => waitingSizes ms) (fun _ => waitingOccupied ms mi) D hN hCa
  · intro i _ j _ hne
    exact (hs' i j hne).disjoint_finsetCells (by positivity)
  · exact hgeometry
  · intro j k
    have hn := hdense j k
    have hw := macroGrid_thick (origin j) a (sizes j) k
    have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
    omega
  · intro t
    exact (gather_waiting_reindex T t).trans (waiting_footprints mirror mo ms mi ha (fun j => hfoot j.rev) t.rev)
  · intro t j _ u hu
    by_cases hj : j.val < t.val
    · simp only [stagePacket, if_pos hj, reverseTransfer] at hu ⊢
      exact ((hheight j u).1 hu).trans (hH₀ t)
    · simp only [stagePacket, if_neg hj, reverseTransfer] at hu ⊢
      exact ((hheight j u).2 hu).trans (hH₀ t)
  · exact hD

end ContinuousRectangleTilings.MultiDenseTransferChain


