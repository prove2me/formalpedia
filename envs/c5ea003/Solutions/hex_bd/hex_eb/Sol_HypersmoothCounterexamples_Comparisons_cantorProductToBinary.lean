-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.cantorProductToBinary
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T16:18:50.703898+00:00
-- url     : https://prove2.me/submissions/91e16fb2-eafe-4149-927c-cdc64b0cb07a

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous

-- BEGIN COMPLETE MODULE HypersmoothProof.Foundations
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem Smooth.equivalence {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
    (hE : Smooth E) : Equivalence E := by
  obtain ⟨q, _, hq⟩ := hE
  exact ⟨fun x => (hq x x).mpr rfl, fun h => (hq _ _).mpr ((hq _ _).mp h).symm,
    fun h h' => (hq _ _).mpr (((hq _ _).mp h).trans ((hq _ _).mp h'))⟩

theorem Smooth.pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {D : Y → Y → Prop} (hD : Smooth D) :
    Smooth (fun x y => D (f x) (f y)) := by
  obtain ⟨q, hq, hclass⟩ := hD
  exact ⟨q ∘ f, hq.comp hf, fun x y => hclass (f x) (f y)⟩

theorem hypersmooth_of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {D : Y → Y → Prop} (hED : BorelReducible E D)
    (hD : Hypersmooth D) : Hypersmooth E := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨F, hF, hmono, hunion⟩ := hD
  exact ⟨fun n x y => F n (f x) (f y), fun n => (hF n).pullback hf,
    fun n x y => hmono n (f x) (f y), fun x y => (hred x y).trans (hunion (f x) (f y))⟩

theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Foundations

-- BEGIN COMPLETE MODULE ComparisonProof.Core
section
                                               
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)

theorem commonFuture_refl {I A : Type*} [AddZeroClass I] (x : I → A) :
    CommonFuture x x :=
  ⟨0, 0, rfl⟩

theorem commonFuture_symm {I A : Type*} [Add I] {x y : I → A}
    (h : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem commonFuture_trans {I A : Type*} [AddCommSemigroup I] {x y z : I → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    forward (c + a) x = forward c (forward a x) := (forward_add_eq c a x).symm
    _ = forward c (forward b y) := congrArg (forward c) hab
    _ = forward b (forward c y) := by rw [forward_add_eq, forward_add_eq, add_comm c b]
    _ = forward b (forward d z) := congrArg (forward b) hcd
    _ = forward (b + d) z := forward_add_eq b d z

theorem commonFuture_of_forward {I A : Type*} [AddMonoid I] (a : I) (x : I → A) :
    CommonFuture x (forward a x) := by
  refine ⟨a, 0, ?_⟩
  funext i
  simp [forward]

theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]

theorem forward_continuous {I A : Type*} [Add I] [TopologicalSpace A] (a : I) :
    Continuous (forward (A := A) a) :=
  continuous_pi fun v => continuous_apply (v + a)

theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem commonFuture_measurableSet {I A : Type*} [Add I] [Countable I]
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (I → A) × (I → A) | CommonFuture p.1 p.2} := by
  classical
  let sets (a b : I) : Set ((I → A) × (I → A)) :=
    ⋂ v : I, {p | p.1 (v + a) = p.2 (v + b)}
  have key : {p : (I → A) × (I → A) | CommonFuture p.1 p.2} = ⋃ a, ⋃ b, sets a b := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sets, Set.mem_iInter]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, congrFun hab⟩, fun ⟨a, b, hab⟩ => ⟨a, b, funext hab⟩⟩
  rw [key]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply (v + a)).comp measurable_fst)
        ((measurable_pi_apply (v + b)).comp measurable_snd)

theorem shiftRel_letterMap_iff {d : ℕ} {A B : Type*} {code : A → B}
    (hinj : Function.Injective code) (x y : Quadrant d → A) :
    ShiftRel d B (code ∘ x) (code ∘ y) ↔ ShiftRel d A x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => hinj (congrFun h v)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => congrArg code (congrFun h v)⟩

theorem shiftRel_letterMap_reduces {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {code : A → B} (hinj : Function.Injective code) (hm : Measurable code) :
    BorelReducible (ShiftRel d A) (ShiftRel d B) :=
  ⟨fun x => code ∘ x, measurable_pi_lambda _ fun _ => hm.comp (measurable_pi_apply _),
    fun x y => (shiftRel_letterMap_iff hinj x y).symm⟩

theorem borelReducible_product_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {E : X → X → Prop} {F : Y → Y → Prop} (G : Z → Z → Prop)
    (h : BorelReducible E F) : BorelReducible (ProdRel E G) (ProdRel F G) := by
  obtain ⟨f, hmf, hred⟩ := h
  exact ⟨fun p => (f p.1, p.2), (hmf.comp measurable_fst).prodMk measurable_snd,
    fun x y => and_congr (hred x.1 y.1) Iff.rfl⟩

theorem borelReducible_to_product_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (y : Y) (hy : F y y) :
    BorelReducible E (ProdRel E F) := by
  refine ⟨fun x => (x, y), measurable_id.prodMk measurable_const, ?_⟩
  intro a b
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem borelReducible_from_subtype {X : Type*} [MeasurableSpace X] (P : Set X)
    (E : X → X → Prop) :
    BorelReducible (fun x y : P => E x.val y.val) E :=
  ⟨Subtype.val, measurable_subtype_coe, fun _ _ => Iff.rfl⟩

theorem borelReducible_sum_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {E : X → X → Prop} {F : Y → Y → Prop} {E' : X' → X' → Prop} {F' : Y' → Y' → Prop}
    (hE : BorelReducible E E') (hF : BorelReducible F F') :
    BorelReducible (SumRel E F) (SumRel E' F') := by
  obtain ⟨f, hf, hrf⟩ := hE
  obtain ⟨g, hg, hrg⟩ := hF
  refine ⟨Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g),
    (measurable_inl.comp hf).sumElim (measurable_inr.comp hg), ?_⟩
  intro a b
  cases a <;> cases b
  · exact hrf _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hrg _ _

theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem shiftRel_bool_to_nat (d : ℕ) : BorelReducible (ShiftRel d Bool) (ShiftRel d ℕ) := by
  let code : Bool → ℕ := fun x => if x then 1 else 0
  have hInj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem strongResidual_disagreements_of_disagreements
    {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) : HasResidualDisagreements x := by
  intro normal hn h hh _
  exact hx normal hn h hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.Core

-- BEGIN COMPLETE MODULE ComparisonProof.LatticeBasics
section
                           
                                                      
                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def natLattice {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

def positivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

theorem natLattice_add {d : ℕ} (a b : Quadrant d) :
    natLattice (a + b) = natLattice a + natLattice b := by
  funext i
  exact Int.natCast_add (a i) (b i)

theorem natLattice_injective (d : ℕ) : Function.Injective (@natLattice d) := by
  intro a b h
  funext i
  exact Int.ofNat.inj (congrFun h i)

theorem positivePart_sub_negativePart {d : ℕ} (h : Fin d → ℤ) :
    natLattice (positivePart h) - natLattice (positivePart (-h)) = h := by
  funext i
  change ((h i).toNat : ℤ) - ((-h i).toNat : ℤ) = h i
  omega

theorem cropDifference_ne_zero {d : ℕ} {a b : Quadrant d} (hab : a ≠ b) :
    cropDifference a b ≠ 0 := by
  intro he
  apply hab
  funext i
  have hi := congrFun he i
  change (a i : ℤ) - (b i : ℤ) = 0 at hi
  omega

theorem positivePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (cropDifference a b) = a := by
  funext i
  change min (a i) (b i) + ((a i : ℤ) - (b i : ℤ)).toNat = a i
  omega

theorem negativePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (-cropDifference a b) = b := by
  funext i
  change min (a i) (b i) + (-((a i : ℤ) - (b i : ℤ))).toNat = b i
  omega

theorem not_disagrees_past_crops {d : ℕ} {A : Type*} {x : Quadrant d → A}
    {a b u : Quadrant d} (h : forward a x = forward b x) (hu : ∀ i, min (a i) (b i) ≤ u i) :
    ¬ Disagrees x (cropDifference a b) u := by
  let v : Quadrant d := fun i => u i - min (a i) (b i)
  have hbase : v + (fun i => min (a i) (b i)) = u := by
    funext i
    exact Nat.sub_add_cancel (hu i)
  have ha : v + a = u + positivePart (cropDifference a b) := by
    calc
      v + a = v + ((fun i => min (a i) (b i)) + positivePart (cropDifference a b)) :=
        congrArg (v + ·) (positivePart_cropDifference a b).symm
      _ = u + positivePart (cropDifference a b) := by rw [← add_assoc, hbase]
  have hb : v + b = u + positivePart (-cropDifference a b) := by
    calc
      v + b = v + ((fun i => min (a i) (b i)) + positivePart (-cropDifference a b)) :=
        congrArg (v + ·) (negativePart_cropDifference a b).symm
      _ = u + positivePart (-cropDifference a b) := by rw [← add_assoc, hbase]
  exact not_not_intro (by simpa only [forward, ha, hb] using congrFun h v)

theorem free_cofinal_disagreements {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hh : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hnone
  let start : Quadrant d := fun _ => n
  have he : forward (start + positivePart h) x = forward (start + positivePart (-h)) x := by
    funext v
    have hv : ∀ i, n ≤ (v + start) i := fun i => Nat.le_add_left n (v i)
    have eq : x ((v + start) + positivePart h) = x ((v + start) + positivePart (-h)) :=
      not_ne_iff.mp (hnone (v + start) hv)
    simpa only [forward, add_assoc] using eq
  have parts : positivePart h = positivePart (-h) :=
    add_left_cancel (hx he)
  apply hh
  rw [← positivePart_sub_negativePart h, parts, sub_self]

theorem exists_twoSidedNormal {d : ℕ} (hd : 2 ≤ d) :
    ∃ L : Fin d → ℤ, TwoSidedNormal L := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, ?_, ?_⟩
  · exact ⟨i, by simp⟩
  · exact ⟨j, by simp [hij.symm]⟩

theorem strongResidual_free {d : ℕ} {A : Type*} (hd : 2 ≤ d)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x) :
    HasFreeTranslates x := by
  intro a b he
  by_contra hne
  obtain ⟨L, hL⟩ := exists_twoSidedNormal hd
  obtain ⟨m, hm⟩ := hx L hL _ (cropDifference_ne_zero hne)
  let n := Finset.univ.sup fun i => min (a i) (b i)
  obtain ⟨u, hu, _, hud⟩ := hm n
  have hmin (i : Fin d) : min (a i) (b i) ≤ n :=
    Finset.le_sup (f := fun j => min (a j) (b j)) (Finset.mem_univ i)
  exact not_disagrees_past_crops he (fun i => le_trans (hmin i) (hu i)) hud

theorem strongResidual_to_residual {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (ResidualRel d) := by
  refine ⟨fun x => ⟨x.val, strongResidual_free hd x.property,
    strongResidual_disagreements_of_disagreements x.property⟩, ?_, fun _ _ => Iff.rfl⟩
  exact measurable_subtype_coe.subtype_mk

theorem normalValue_add {d : ℕ} (L a b : Fin d → ℤ) :
    NormalValue L (a + b) = NormalValue L a + NormalValue L b := by
  simp [NormalValue, mul_add, Finset.sum_add_distrib]

theorem normalValue_mul {d : ℕ} (L a : Fin d → ℤ) (k : ℤ) :
    NormalValue L (fun i => k * a i) = k * NormalValue L a := by
  rw [NormalValue, NormalValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoSidedNormal_positive_ray {d : ℕ} {L : Fin d → ℤ}
    (hL : TwoSidedNormal L) :
    ∃ p : Quadrant d, (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 := by
  classical
  let pos (i : Fin d) : ℤ := max (L i) 0
  let neg (i : Fin d) : ℤ := max (-L i) 0
  let P := ∑ i, pos i
  let N := ∑ i, neg i
  have hP : 0 < P := by
    obtain ⟨i, hi⟩ := hL.1
    exact lt_of_lt_of_le (lt_of_lt_of_le hi (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i))
  have hN : 0 < N := by
    obtain ⟨i, hi⟩ := hL.2
    have hni : 0 < -L i := by omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hni (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (-L j) 0) (Finset.mem_univ i))
  let v : Fin d → ℤ := fun i => if 0 < L i then N else P
  have hv (i : Fin d) : 0 < v i := by
    dsimp [v]
    split <;> assumption
  have hvNat (i : Fin d) : 0 < (v i).toNat := by
    have h := hv i
    omega
  refine ⟨fun i => (v i).toNat, hvNat, ?_⟩
  have cast : natLattice (fun i => (v i).toNat) = v :=
    funext fun i => Int.toNat_of_nonneg (le_of_lt (hv i))
  rw [cast]
  calc
    NormalValue L v = ∑ i, (pos i * N - neg i * P) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < L i
      · have h' : -L i ≤ 0 := by omega
        simp [v, h, pos, neg, max_eq_left (le_of_lt h), max_eq_right h']
      · have h0 : L i ≤ 0 := by omega
        have h' : 0 ≤ -L i := by omega
        simp [v, h, pos, neg, max_eq_right h0, max_eq_left h']
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change P * N - N * P = 0
      ring

theorem cofinal_finite_disjunction {d : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → Quadrant d → Prop} (h : IsCofinal fun u => ∃ i, P i u) :
    ∃ i, IsCofinal (P i) := by
  classical
  by_contra hn
  have bounds (i : ι) : ∃ b : ℕ, ∀ u : Quadrant d, (∀ j, b ≤ u j) → ¬ P i u := by
    have hi : ¬ IsCofinal (P i) := fun hp => hn ⟨i, hp⟩
    unfold IsCofinal at hi
    push_neg at hi
    exact hi
  choose b hb using bounds
  obtain ⟨u, hu, i, hui⟩ := h (Finset.univ.sup b)
  exact hb i u (fun j => le_trans (Finset.le_sup (Finset.mem_univ i)) (hu j)) hui

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.LatticeBasics

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLimits
section
                                    
                                           
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def tailOrbitSites {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) : Set (Quadrant d → A) :=
  {y | ∃ u : Quadrant d, (∀ i, n ≤ u i) ∧ forward u x = y}

theorem tailOrbitSites_antitone {d : ℕ} {A : Type*} (x : Quadrant d → A) :
    Antitone (tailOrbitSites x) := by
  intro a b hab y hy
  obtain ⟨u, hu, e⟩ := hy
  exact ⟨u, fun i => hab.trans (hu i), e⟩

theorem tailOrbitSites_nonempty {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) :
    (tailOrbitSites x n).Nonempty :=
  ⟨forward (fun _ => n) x, fun _ => n, fun _ => le_rfl, rfl⟩

theorem tailOrbitLimit_closed {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) : IsClosed (tailOrbitLimit x) :=
  isClosed_iInter fun _ => isClosed_closure

theorem tailOrbitLimit_nonempty {d : ℕ} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) : (tailOrbitLimit x).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (tailOrbitSites x n))
    (fun n => closure_mono (tailOrbitSites_antitone x (Nat.le_succ n)))
    (fun n => (tailOrbitSites_nonempty x n).mono subset_closure)
    isClosed_closure.isCompact (fun _ => isClosed_closure)

theorem forward_swap {d : ℕ} {A : Type*} (a b : Quadrant d) (x : Quadrant d → A) :
    forward a (forward b x) = forward b (forward a x) := by
  rw [forward_add_eq, forward_add_eq, add_comm a b]

theorem tailOrbitSites_forward_image {d : ℕ} {A : Type*} (x : Quadrant d → A)
    (a : Quadrant d) (n : ℕ) :
    forward a '' tailOrbitSites x n = tailOrbitSites (forward a x) n := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, forward_swap u a x⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨forward u x, ⟨u, hu, rfl⟩, forward_swap a u x⟩

theorem tailOrbitLimit_forward_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) : tailOrbitLimit (forward a x) = tailOrbitLimit x := by
  classical
  ext z
  change z ∈ ⋂ n, closure (tailOrbitSites (forward a x) n) ↔
    z ∈ ⋂ n, closure (tailOrbitSites x n)
  simp only [Set.mem_iInter]
  constructor
  · intro hz n
    exact closure_mono (show tailOrbitSites (forward a x) n ⊆ tailOrbitSites x n from by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v + a, fun i => (hv i).trans (Nat.le_add_right (v i) (a i)),
        (forward_add_eq v a x).symm⟩) (hz n)
  · intro hz n
    let m := Finset.univ.sup a
    exact closure_mono (show tailOrbitSites x (n + m) ⊆ tailOrbitSites (forward a x) n from by
      rintro _ ⟨v, hv, rfl⟩
      have ha (i : Fin d) : a i ≤ m := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hpoint (i : Fin d) : n + a i ≤ v i := (Nat.add_le_add_left (ha i) n).trans (hv i)
      let u : Quadrant d := fun i => v i - a i
      have heq : u + a = v := funext fun i =>
        Nat.sub_add_cancel ((Nat.le_add_left (a i) n).trans (hpoint i))
      exact ⟨u, fun i => Nat.le_sub_of_add_le (hpoint i), by rw [forward_add_eq, heq]⟩)
      (hz (n + m))

theorem tailOrbitLimit_commonFuture_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    {x y : Quadrant d → A} (h : CommonFuture x y) : tailOrbitLimit x = tailOrbitLimit y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← tailOrbitLimit_forward_eq x a, ← tailOrbitLimit_forward_eq y b, hab]

theorem forward_mem_tailOrbitLimit {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) : forward a z ∈ tailOrbitLimit x := by
  have h (n : ℕ) : forward a z ∈ closure (tailOrbitSites (forward a x) n) := by
    rw [← tailOrbitSites_forward_image x a n]
    exact closure_subset_preimage_closure_image (forward_continuous a) (Set.mem_iInter.mp hz n)
  rw [← tailOrbitLimit_forward_eq x a]
  exact Set.mem_iInter.mpr h


theorem forward_surjective_on_tailOrbitLimit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) :
    ∃ w ∈ tailOrbitLimit x, forward a w = z := by
  let T (n : ℕ) : Set (Quadrant d → A) :=
    closure (tailOrbitSites x n) ∩ (forward a) ⁻¹' {z}
  have closed (n : ℕ) : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_singleton.preimage (forward_continuous a))
  have hnon (n : ℕ) : (T n).Nonempty := by
    have sub : tailOrbitSites (forward a x) n ⊆ forward a '' closure (tailOrbitSites x n) := by
      rw [← tailOrbitSites_forward_image x a n]
      exact Set.image_mono subset_closure
    have hci : IsClosed (forward a '' closure (tailOrbitSites x n)) :=
      (isClosed_closure.isCompact.image (forward_continuous a)).isClosed
    have member : z ∈ closure (tailOrbitSites (forward a x) n) := by
      rw [← tailOrbitLimit_forward_eq x a] at hz
      exact Set.mem_iInter.mp hz n
    obtain ⟨w, hw, heq⟩ := closure_minimal sub hci member
    exact ⟨w, hw, heq⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => Set.inter_subset_inter_left _ (closure_mono (tailOrbitSites_antitone x (Nat.le_succ n))))
    hnon (closed 0).isCompact closed
  exact ⟨w, Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hw n).1, (Set.mem_iInter.mp hw 0).2⟩

theorem tailOrbitLimit_hits_iff_cofinal {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    (tailOrbitLimit x ∩ U).Nonempty ↔ IsCofinal (fun u => forward u x ∈ U) := by
  constructor
  · rintro ⟨z, hzK, hzU⟩ n
    have hin : z ∈ closure (tailOrbitSites x n) := Set.mem_iInter.mp hzK n
    obtain ⟨y, hyU, ⟨u, hu, rfl⟩⟩ := mem_closure_iff.mp hin U hU.2 hzU
    exact ⟨u, hu, hyU⟩
  · intro h
    let T (n : ℕ) := closure (tailOrbitSites x n ∩ U)
    have hnon (n : ℕ) : (T n).Nonempty := by
      obtain ⟨u, hu, hy⟩ := h n
      exact ⟨forward u x, subset_closure ⟨⟨u, hu, rfl⟩, hy⟩⟩
    have dec (n : ℕ) : T (n + 1) ⊆ T n :=
      closure_mono (Set.inter_subset_inter_left _ (tailOrbitSites_antitone x (Nat.le_succ n)))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T dec
      hnon isClosed_closure.isCompact (fun _ => isClosed_closure)
    refine ⟨z, Set.mem_iInter.mpr ?_, closure_minimal Set.inter_subset_right hU.1
      (Set.mem_iInter.mp hz 0)⟩
    intro n
    exact closure_mono Set.inter_subset_left (Set.mem_iInter.mp hz n)

theorem measurableSet_tailOrbitLimit_hits {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} := by
  have he : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x | (∀ i, n ≤ u i) ∧ forward u x ∈ U} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, IsCofinal] using
      tailOrbitLimit_hits_iff_cofinal x hU
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => ?_
  by_cases hu : ∀ i, n ≤ u i
  · have eq : {x : Quadrant d → A | (∀ i, n ≤ u i) ∧ forward u x ∈ U} = (forward u) ⁻¹' U := by
      ext x
      simp [hu]
    rw [eq]
    exact hU.2.measurableSet.preimage (forward_measurable u)
  · simp [hu]

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLimits

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitCounts
section
                                  
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def probeCylinder {J X : Type*} (obs : J → X → Bool) (spec : List (J × Bool)) : Set X :=
  {x | ∀ q ∈ spec, obs q.1 x = q.2}

@[simp] theorem mem_probeCylinder_nil {J X : Type*} (obs : J → X → Bool) (x : X) :
    x ∈ probeCylinder obs [] := by simp [probeCylinder]

theorem probeCylinder_cons {J X : Type*} (obs : J → X → Bool) (q : J × Bool)
    (spec : List (J × Bool)) :
    probeCylinder obs (q :: spec) = {x | obs q.1 x = q.2} ∩ probeCylinder obs spec := by
  ext x
  simp [probeCylinder, or_imp, forall_and]

theorem probeEq_isClopen {X : Type*} [TopologicalSpace X] {p : X → Bool}
    (h : Continuous p) (b : Bool) : IsClopen {x | p x = b} :=
  ⟨isClosed_singleton.preimage h, (isOpen_discrete {b}).preimage h⟩

theorem probeCylinder_isClopen {J X : Type*} [TopologicalSpace X] (obs : J → X → Bool)
    (hc : ∀ j, Continuous (obs j)) (p : List (J × Bool)) :
    IsClopen (probeCylinder obs p) := by
  induction p with
  | nil =>
    have eq : probeCylinder obs [] = Set.univ := by ext x; simp
    rw [eq]
    exact isClopen_univ
  | cons q p ih =>
    rw [probeCylinder_cons]
    exact (probeEq_isClopen (hc q.1) q.2).inter ih

def setAtLeast {X : Type*} (K : Set X) (n : ℕ) : Prop :=
  ∃ f : Fin n → X, Function.Injective f ∧ ∀ i, f i ∈ K

theorem setAtLeast_iff_ncard {X : Type*} {K : Set X} (hK : K.Finite) (n : ℕ) :
    setAtLeast K n ↔ n ≤ K.ncard := by
  classical
  letI : Fintype K := hK.fintype
  have card : Fintype.card K = K.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  constructor
  · rintro ⟨f, hf, hmem⟩
    let g (i : Fin n) : K := ⟨f i, hmem i⟩
    have inj : Function.Injective g := by
      intro a b h
      exact hf (congrArg Subtype.val h)
    simpa only [Fintype.card_fin, card] using Fintype.card_le_of_injective g inj
  · intro hn
    let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    have hn' : n ≤ Fintype.card K := card.symm ▸ hn
    let g (i : Fin n) : K := e.symm (Fin.castLE hn' i)
    have inj : Function.Injective g := e.symm.injective.comp (Fin.castLE_injective hn')
    exact ⟨fun i => (g i).val, Subtype.val_injective.comp inj, fun i => (g i).property⟩

theorem setInfinite_iff_setAtLeast {X : Type*} (K : Set X) :
    K.Infinite ↔ ∀ n, setAtLeast K n := by
  constructor
  · intro hi n
    obtain ⟨S, hS, hc⟩ := hi.exists_subset_card_eq n
    have hfinite := S.finite_toSet
    have eq : (↑S : Set X).ncard = n := by simpa using hc
    obtain ⟨f, hinj, hf⟩ :=
      (setAtLeast_iff_ncard hfinite n).mpr (le_of_eq eq.symm)
    exact ⟨f, hinj, fun i => hS (hf i)⟩
  · intro hu hf
    have h := (setAtLeast_iff_ncard hf (K.ncard + 1)).mp (hu _)
    omega

theorem setAtLeast_iff_cylinders {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (K : Set X) (n : ℕ) :
    setAtLeast K n ↔ ∃ p : Fin n → List (J × Bool),
      Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (K ∩ probeCylinder obs (p i)).Nonempty := by
  classical
  constructor
  · rintro ⟨f, hinj, hmem⟩
    let D := Σ i : Fin n, {j : Fin n // i ≠ j}
    let sep (x : D) : J := Classical.choose (hsep (fun h => x.2.property (hinj h)))
    let I : Finset J := Finset.univ.image sep
    let p (i : Fin n) : List (J × Bool) := I.toList.map (fun j => (j, obs j (f i)))
    refine ⟨p, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      let k : D := ⟨i, j, hij⟩
      let t := sep k
      have key : obs t (f i) ≠ obs t (f j) :=
        Classical.choose_spec (hsep (fun h => k.2.property (hinj h)))
      have ht : t ∈ I := Finset.mem_image_of_mem sep (Finset.mem_univ k)
      have at_i := hxi (t, obs t (f i))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      have at_j := hxj (t, obs t (f j))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      exact key (at_i.symm.trans at_j)
    · intro i
      refine ⟨f i, hmem i, ?_⟩
      intro q hq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      rfl
  · rintro ⟨p, hpair, hhit⟩
    choose f hf using hhit
    refine ⟨f, ?_, fun i => (hf i).1⟩
    intro i j he
    by_contra hij
    exact (Set.disjoint_left.mp (hpair hij)) (hf i).2 (by simpa only [he] using (hf j).2)

theorem measurableSet_tailOrbitAtLeast {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} := by
  have eq : {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} =
      ⋃ p : Fin n → List (J × Bool), {x |
        Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
          ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iUnion, Set.inter_assoc] using
      setAtLeast_iff_cylinders obs hsep (tailOrbitLimit x ∩ U) n
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j)))
  · have he : {x : Quadrant d → A | Pairwise (fun i j => Disjoint
        (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} =
        ⋂ i, {x | (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
      ext x
      simp [hp]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_tailOrbitLimit_hits (hU.inter (probeCylinder_isClopen obs hc (p i)))
  · simp [hp]

theorem measurableSet_tailOrbitInfinite {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} := by
  have eq : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} =
      ⋂ n, {x | setAtLeast (tailOrbitLimit x ∩ U) n} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter] using
      setInfinite_iff_setAtLeast (tailOrbitLimit x ∩ U)
  rw [eq]
  exact MeasurableSet.iInter fun n => measurableSet_tailOrbitAtLeast obs hc hsep hU n


theorem measurable_tailOrbit_ncard {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    Measurable fun x : Quadrant d → A => (tailOrbitLimit x).ncard := by
  let InfiniteTail := {x : Quadrant d → A | (tailOrbitLimit x).Infinite}
  let Enough (n : ℕ) := {x : Quadrant d → A | setAtLeast (tailOrbitLimit x) n}
  have hinf : MeasurableSet InfiniteTail := by
    simpa [InfiniteTail] using measurableSet_tailOrbitInfinite obs hc hsep isClopen_univ
  have henough (n : ℕ) : MeasurableSet (Enough n) := by
    simpa [Enough] using measurableSet_tailOrbitAtLeast obs hc hsep isClopen_univ n
  apply measurable_to_countable'
  intro n
  have eq : (fun x : Quadrant d → A => (tailOrbitLimit x).ncard) ⁻¹' {n} =
      (InfiniteTailᶜ ∩ Enough n ∩ (Enough (n + 1))ᶜ) ∪
      (if n = 0 then InfiniteTail else ∅) := by
    classical
    ext x
    change (tailOrbitLimit x).ncard = n ↔ _
    by_cases h : (tailOrbitLimit x).Finite
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      have ni : x ∉ InfiniteTail := fun hi => hi h
      have good (k : ℕ) : x ∈ Enough k ↔ k ≤ (tailOrbitLimit x).ncard :=
        setAtLeast_iff_ncard h k
      have nfalse : x ∉ (if n = 0 then InfiniteTail else ∅) := by
        split <;> simp_all
      rw [good n, good (n + 1)]
      simp [ni, nfalse]
      omega
    · have hi : x ∈ InfiniteTail := h
      rw [(show (tailOrbitLimit x).Infinite from h).ncard]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hi, not_true_eq_false,
        false_and, false_or]
      by_cases hn : n = 0
      · simp [hn, hi]
      · simp [hn, Ne.symm hn]
  rw [eq]
  refine ((hinf.compl.inter (henough n)).inter (henough (n + 1)).compl).union ?_
  split
  · exact hinf
  · exact MeasurableSet.empty

/-- Reading each bit at each site separates Cantor-valued arrays by clopen tests. -/
def cantorArrayProbe {d : ℕ} (q : Quadrant d × ℕ) (x : Quadrant d → Cantor) : Bool :=
  x q.1 q.2

theorem cantorArrayProbe_continuous {d : ℕ} (q : Quadrant d × ℕ) :
    Continuous (cantorArrayProbe q) :=
  (continuous_apply q.2).comp (continuous_apply q.1)

theorem cantorArrayProbe_separates {d : ℕ} {x y : Quadrant d → Cantor} (h : x ≠ y) :
    ∃ q, cantorArrayProbe q x ≠ cantorArrayProbe q y := by
  by_contra! he
  exact h (funext fun u => funext fun j => he (u, j))

theorem measurable_cantorTailOrbit_ncard (d : ℕ) :
    Measurable fun x : Quadrant d → Cantor => (tailOrbitLimit x).ncard :=
  measurable_tailOrbit_ncard cantorArrayProbe cantorArrayProbe_continuous cantorArrayProbe_separates

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitCounts

-- BEGIN COMPLETE MODULE ComparisonProof.SiteAxis
section
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def axisSite {d : ℕ} (i : Fin d) (n : ℕ) : Quadrant d :=
  fun j => if j = i then n else 0

@[simp] theorem axisSite_zero {d : ℕ} (i : Fin d) : axisSite i 0 = 0 := by
  funext j
  simp [axisSite]

theorem axisSite_add {d : ℕ} (i : Fin d) (n m : ℕ) :
    axisSite i n + axisSite i m = axisSite i (n + m) := by
  funext j
  by_cases h : j = i <;> simp [axisSite, h]

theorem axisSite_ne_zero {d : ℕ} (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    axisSite i n ≠ 0 := by
  intro e
  apply hn
  simpa [axisSite] using congrFun e i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SiteAxis

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteTail
section
                                  
                               
                                         
                                

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A coordinate shift on a finite tail limit set is a permutation;
the factorial of the set's size is a period. -/
theorem forward_axis_factorial_fixes_tailOrbit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (hK : (tailOrbitLimit x).Finite)
    (i : Fin d) {z : Quadrant d → A} (hz : z ∈ tailOrbitLimit x) :
    forward (axisSite i ((tailOrbitLimit x).ncard.factorial)) z = z := by
  classical
  let K := tailOrbitLimit x
  letI : Fintype K := hK.fintype
  let g (w : K) : K :=
    ⟨forward (axisSite i 1) w.val, forward_mem_tailOrbitLimit x (axisSite i 1) w.property⟩
  have surj : Function.Surjective g := by
    intro w
    obtain ⟨v, hv, eq⟩ := forward_surjective_on_tailOrbitLimit x (axisSite i 1) w.property
    exact ⟨⟨v, hv⟩, Subtype.ext eq⟩
  let perm : Equiv.Perm K := Equiv.ofBijective g
    ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have iterate (n : ℕ) (w : K) :
      ((perm ^ n) w).val = forward (axisSite i n) w.val := by
    induction n generalizing w with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, axisSite_zero]
      funext j
      simp [forward]
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change forward (axisSite i n) (forward (axisSite i 1) w.val) =
        forward (axisSite i (n + 1)) w.val
      rw [forward_add_eq, axisSite_add]
  have pow1 : perm ^ Fintype.card (Equiv.Perm K) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact pow_card_eq_one'
  rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at pow1
  let w : K := ⟨z, hz⟩
  have eq := congrArg (fun e : Equiv.Perm K => (e w).val) pow1
  simpa only [iterate, Equiv.Perm.one_apply] using eq

theorem finiteTail_bit_eventually_agrees {d : ℕ} (x : Quadrant d → Cantor)
    (hK : (tailOrbitLimit x).Finite) (i : Fin d) (j : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ k, n ≤ u k) →
      x u j = x (u + axisSite i ((tailOrbitLimit x).ncard.factorial)) j := by
  let v := axisSite i ((tailOrbitLimit x).ncard.factorial)
  let U := {z : Quadrant d → Cantor | z 0 j ≠ z v j}
  have eqU : U =
      ({z : Quadrant d → Cantor | z 0 j = true} ∩ {z | z v j = false}) ∪
      ({z : Quadrant d → Cantor | z 0 j = false} ∩ {z | z v j = true}) := by
    ext z
    change (z 0 j ≠ z v j) ↔ _
    cases e₁ : z 0 j <;> cases e₂ : z v j <;> simp [e₁, e₂]
  have hU : IsClopen U := by
    rw [eqU]
    exact ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) true).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) false)).union
      ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) false).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) true))
  have hm : ¬ (tailOrbitLimit x ∩ U).Nonempty := by
    rintro ⟨z, hz, hbad⟩
    have hper := congrFun (congrFun (forward_axis_factorial_fixes_tailOrbit x hK i hz) 0) j
    exact hbad (by simpa [forward, v] using hper.symm)
  have hCof := mt (tailOrbitLimit_hits_iff_cofinal x hU).mpr hm
  unfold IsCofinal at hCof
  push_neg at hCof
  obtain ⟨n, hn⟩ := hCof
  refine ⟨n, fun u hu => ?_⟩
  have h := hn u hu
  change ¬ ((forward u x) 0 j ≠ (forward u x) v j) at h
  simpa [forward, v, add_comm] using h

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteTail

-- BEGIN COMPLETE MODULE ComparisonProof.CountableSelection
section
                                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem measurableSet_countable_choice_test {X I : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {chooseIndex : X → I} (hIndex : Measurable chooseIndex) {P : I → X → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (chooseIndex x) x} := by
  have eq : {x | P (chooseIndex x) x} = ⋃ i, (chooseIndex ⁻¹' {i}) ∩ {x | P i x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, h, hp⟩ => h.symm ▸ hp⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((MeasurableSet.singleton i).preimage hIndex).inter (hP i)

theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))

theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.CountableSelection

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteClock
section
                                 
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev FiniteFreeCantor (d : ℕ) :=
  {x : Quadrant d → Cantor // (tailOrbitLimit x).Finite ∧ HasFreeTranslates x}

theorem hasFreeTranslates_forward {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) (a : Quadrant d) : HasFreeTranslates (forward a x) := by
  intro b c h
  change forward b (forward a x) = forward c (forward a x) at h
  rw [forward_add_eq, forward_add_eq] at h
  exact add_right_cancel (hx h)

def finiteFreeForward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    FiniteFreeCantor d :=
  ⟨forward a x.val, (tailOrbitLimit_forward_eq x.val a).symm ▸ x.property.1,
    hasFreeTranslates_forward x.property.2 a⟩

theorem finiteFreeForward_measurable {d : ℕ} (a : Quadrant d) :
    Measurable (finiteFreeForward a) :=
  ((forward_measurable a).comp measurable_subtype_coe).subtype_mk

noncomputable def finiteOrbitPeriod {d : ℕ} (x : FiniteFreeCantor d) : ℕ :=
  (tailOrbitLimit x.val).ncard.factorial

@[simp] theorem finiteOrbitPeriod_forward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    finiteOrbitPeriod (finiteFreeForward a x) = finiteOrbitPeriod x := by
  exact congrArg (fun K : Set (Quadrant d → Cantor) => K.ncard.factorial)
    (tailOrbitLimit_forward_eq x.val a)

def finiteOrbitDisagrees {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) (j : ℕ) : Prop :=
  ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i (finiteOrbitPeriod x)) j

theorem finiteOrbitDisagrees_exists {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    ∃ j, finiteOrbitDisagrees i x j := by
  by_contra! h
  let v := axisSite i (finiteOrbitPeriod x)
  have equal : forward v x.val = forward 0 x.val := by
    funext u j
    have e : x.val u j = x.val (u + axisSite i (finiteOrbitPeriod x)) j :=
      not_ne_iff.mp (fun ne => h j ⟨u, ne⟩)
    simpa [forward, v] using e.symm
  exact axisSite_ne_zero i (Nat.factorial_ne_zero _) (x.property.2 equal)

/-- The first layer on which the factorial period of the tail limit still
has a disagreement. Its value tends to infinity along deep crops. -/
noncomputable def finiteTailClock {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) : ℕ := by
  classical
  exact Nat.find (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_spec {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    finiteOrbitDisagrees i x (finiteTailClock i x) := by
  classical
  exact Nat.find_spec (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_measurable {d : ℕ} (i : Fin d) :
    Measurable (finiteTailClock i) := by
  classical
  have hp : Measurable (finiteOrbitPeriod (d := d)) :=
    (measurable_of_countable Nat.factorial).comp
      ((measurable_cantorTailOrbit_ncard d).comp measurable_subtype_coe)
  refine measurable_find (finiteOrbitDisagrees_exists i) fun j => ?_
  refine measurableSet_countable_choice_test
    (P := fun m x => ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i m) j) hp fun m => ?_
  have e : {x : FiniteFreeCantor d | ∃ u, x.val u j ≠ x.val (u + axisSite i m) j} =
      ⋃ u : Quadrant d, {x : FiniteFreeCantor d | x.val u j ≠ x.val (u + axisSite i m) j} := by
    ext x
    simp
  rw [e]
  refine MeasurableSet.iUnion fun u =>
    (measurableSet_eq_fun ?_ ?_).compl
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply u).comp measurable_subtype_coe)
  · exact (measurable_pi_apply j).comp
      ((measurable_pi_apply (u + axisSite i m)).comp measurable_subtype_coe)

theorem finiteTailClock_uniform_growth {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d)
    (bound : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ j, n ≤ u j) →
      bound ≤ finiteTailClock i (finiteFreeForward u x) := by
  classical
  choose n hn using finiteTail_bit_eventually_agrees x.val x.property.1 i
  let N := (Finset.range bound).sup n
  refine ⟨N, ?_⟩
  intro u hu
  by_contra! h
  let k := finiteTailClock i (finiteFreeForward u x)
  have hk : n k ≤ N := Finset.le_sup (f := n) (Finset.mem_range.mpr h)
  obtain ⟨w, hw⟩ := finiteTailClock_spec i (finiteFreeForward u x)
  have eq := hn k (w + u) (fun j => hk.trans ((hu j).trans (Nat.le_add_left (u j) (w j))))
  apply hw
  change x.val (w + u) k =
    x.val (w + axisSite i (finiteOrbitPeriod (finiteFreeForward u x)) + u) k
  rw [finiteOrbitPeriod_forward, add_right_comm w]
  exact eq

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteClock

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteProduct
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def FiniteFreeCantorRel (d : ℕ) (x y : FiniteFreeCantor d) : Prop :=
  CommonFuture x.val y.val

/-- The finite-limit clock stores the parameter sequence beyond a
common index that tends uniformly to infinity in deep orthants. -/
theorem finiteFreeProduct_to_cantor {d : ℕ} (axis : Fin d) :
    BorelReducible (ProdRel (FiniteFreeCantorRel d) E1) (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      ((Quadrant d → Cantor) × ℕ × (ℕ → Cantor))
  let X := FiniteFreeCantor d × (ℕ → Cantor)
  let clock (p : X) (u : Quadrant d) :=
    finiteTailClock axis (finiteFreeForward u p.1)
  let tuple (p : X) (u : Quadrant d) :=
    (forward u p.1.val, clock p u, fun j => p.2 (clock p u + j))
  let name (p : X) (u : Quadrant d) := code (tuple p u)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro u
    have hclock : Measurable fun p : X => clock p u :=
      (finiteTailClock_measurable axis).comp ((finiteFreeForward_measurable u).comp measurable_fst)
    have hcrop : Measurable fun p : X => forward u p.1.val :=
      (forward_measurable u).comp (measurable_subtype_coe.comp measurable_fst)
    have hseq : Measurable fun p : X => fun j => p.2 (clock p u + j) := by
      apply measurable_pi_lambda
      intro j
      exact measurable_countable_eval measurable_snd
        ((measurable_of_countable (fun n : ℕ => n + j)).comp hclock)
    exact hc.comp (hcrop.prodMk (hclock.prodMk hseq))
  refine ⟨name, hmeas, ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨a, b, hab⟩, ⟨k, hk⟩⟩
    obtain ⟨m, hm⟩ := finiteTailClock_uniform_growth axis x.1 k
    let pad : Quadrant d := fun _ => m
    have he := commonFuture_pad hab pad
    refine ⟨a + pad, b + pad, ?_⟩
    funext w
    let u := w + (a + pad)
    let v := w + (b + pad)
    have states : forward u x.1.val = forward v y.1.val := by
      simpa only [u, v, forward_add_eq] using congrArg (forward w) he
    have sameClock : clock x u = clock y v :=
      congrArg (finiteTailClock axis) (Subtype.ext states)
    have deep : ∀ j, m ≤ u j := by
      intro j
      change m ≤ w j + (a j + m)
      omega
    have bound : k ≤ clock x u := hm u deep
    have sameTail : (fun j => x.2 (clock x u + j)) = fun j => y.2 (clock y v + j) := by
      funext j
      rw [← sameClock]
      exact hk _ (bound.trans (Nat.le_add_right _ _))
    change code (tuple x u) = code (tuple y v)
    exact congrArg code (Prod.ext states (Prod.ext sameClock sameTail))
  · rintro ⟨a, b, hab⟩
    have he := congrFun hab 0
    have htuple : tuple x a = tuple y b := hinj (by simpa [forward, name] using he)
    have hstates := congrArg Prod.fst htuple
    have hclock := congrArg (fun p => p.2.1) htuple
    have hsuffix := congrArg (fun p => p.2.2) htuple
    refine ⟨⟨a, b, hstates⟩, clock x a, ?_⟩
    intro t ht
    have eq := congrFun hsuffix (t - clock x a)
    change x.2 (clock x a + (t - clock x a)) =
      y.2 (clock y b + (t - clock x a)) at eq
    change clock x a = clock y b at hclock
    rwa [← hclock, Nat.add_sub_of_le ht] at eq

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteProduct

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLabelSplit
section
                                  
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def labelSplit {J X : Type*} (obs : J → X → Bool) (K : Set X)
    (spec : List (J × Bool)) (q : J × Bool) : Prop :=
  (K ∩ probeCylinder obs (q :: spec)).Infinite ∧
    (K ∩ probeCylinder obs ((q.1, !q.2) :: spec)).Nonempty

theorem exists_labelSplit {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {K : Set X} {spec : List (J × Bool)} (h : (K ∩ probeCylinder obs spec).Infinite) :
    ∃ q, labelSplit obs K spec q := by
  obtain ⟨f, hf, hmem⟩ := (setInfinite_iff_setAtLeast _).mp h 2
  let x := f 0
  let y := f 1
  have hx : x ∈ K ∩ probeCylinder obs spec := hmem 0
  have hy : y ∈ K ∩ probeCylinder obs spec := hmem 1
  have different : x ≠ y := fun he => (by decide : (0 : Fin 2) ≠ 1) (hf he)
  obtain ⟨j, hj⟩ := hsep different
  let b := obs j x
  let L := K ∩ probeCylinder obs ((j, b) :: spec)
  let R := K ∩ probeCylinder obs ((j, !b) :: spec)
  have hyb : obs j y = !b := by
    dsimp [b]
    cases h₁ : obs j x <;> cases h₂ : obs j y <;> simp_all
  have hL : L.Nonempty :=
    ⟨x, hx.1, by rw [probeCylinder_cons]; exact ⟨rfl, hx.2⟩⟩
  have hR : R.Nonempty :=
    ⟨y, hy.1, by rw [probeCylinder_cons]; exact ⟨hyb, hy.2⟩⟩
  have cover : L ∪ R = K ∩ probeCylinder obs spec := by
    ext z
    simp only [L, R, probeCylinder_cons, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    cases e : obs j z <;> cases b <;> simp_all
  by_cases hli : L.Infinite
  · exact ⟨(j, b), hli, hR⟩
  · have hfin : L.Finite := Classical.not_not.mp hli
    have hri : R.Infinite := fun hfR => h (cover ▸ hfin.union hfR)
    refine ⟨(j, !b), hri, ?_⟩
    simpa [labelSplit, Bool.not_not, L] using hL

theorem measurableSet_tailLabelSplit {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (spec : List (J × Bool)) (q : J × Bool) :
    MeasurableSet {x : Quadrant d → A | labelSplit obs (tailOrbitLimit x) spec q} :=
  (measurableSet_tailOrbitInfinite obs hc hsep (probeCylinder_isClopen obs hc (q :: spec))).inter
    (measurableSet_tailOrbitLimit_hits (probeCylinder_isClopen obs hc ((q.1, !q.2) :: spec)))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLabelSplit

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLabels
section
                                      
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

set_option maxHeartbeats 1400000 in
/-- The tail-limit partition gives a Borel label whose every value occurs
in every translated orthant on the infinite-tail stratum. -/
theorem exists_cofinal_tailLabel {d : ℕ} {A J : Type*} [Countable J] [Nonempty J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    ∃ label : InfiniteTailOrbitArray d A → ℕ, Measurable label ∧
      ∀ (x : InfiniteTailOrbitArray d A) (a : Quadrant d) (j : ℕ),
        ∃ (u : Quadrant d) (z : InfiniteTailOrbitArray d A),
          (∀ i, a i ≤ u i) ∧ z.val = forward u x.val ∧ label z = j := by
  classical
  let X := InfiniteTailOrbitArray d A
  let K (x : X) := tailOrbitLimit x.val
  let Q := J × Bool
  let L := List Q
  letI : Encodable Q := Encodable.ofCountable Q
  letI : MeasurableSpace Q := ⊤
  letI : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  letI : MeasurableSpace L := ⊤
  letI : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  let dflt : Q := (Classical.choice (inferInstance : Nonempty J), false)
  let named (k : ℕ) : Q := (Encodable.decode k : Option Q).getD dflt
  have named_eq (q : Q) : named (Encodable.encode q) = q := by
    simp [named, Encodable.encodek]
  let ok (x : X) (l : L) (n : ℕ) := labelSplit obs (K x) l (named n)
  have exists_ok (x : X) (l : L) (hi : (K x ∩ probeCylinder obs l).Infinite) :
      ∃ n, ok x l n := by
    obtain ⟨q, hq⟩ := exists_labelSplit obs hsep hi
    refine ⟨Encodable.encode q, ?_⟩
    change labelSplit obs (K x) l (named (Encodable.encode q))
    rwa [named_eq]
  let select (x : X) (l : L) : Q :=
    if h : ∃ n, ok x l n then named (Nat.find h) else dflt
  have select_good (x : X) (l : L) (h : ∃ n, ok x l n) :
      labelSplit obs (K x) l (select x l) := by
    change labelSplit obs (K x) l
      (if h : ∃ n, ok x l n then named (Nat.find h) else dflt)
    rw [dif_pos h]
    exact Nat.find_spec h
  let stage (x : X) : ℕ → L :=
    Nat.rec [] (fun _ l => select x l :: l)
  let pick (x : X) (n : ℕ) := select x (stage x n)
  let dropped (x : X) (n : ℕ) := ((pick x n).1, !(pick x n).2) :: stage x n
  have good (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (stage x n)).Infinite := by
    induction n with
    | zero => simpa [stage, probeCylinder, K] using x.property
    | succ n hn => exact (select_good x (stage x n) (exists_ok x (stage x n) hn)).1
  have hit (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (dropped x n)).Nonempty :=
    (select_good x (stage x n) (exists_ok x _ (good x n))).2
  have hstep (n : ℕ) (hm : Measurable fun x : X => stage x n) :
      Measurable fun x : X => pick x n := by
    have ex (x : X) : ∃ k, ok x (stage x n) k := exists_ok x _ (good x n)
    have htests (k : ℕ) : MeasurableSet {x : X | ok x (stage x n) k} := by
      refine measurableSet_countable_choice_test (P := fun l x => ok x l k) hm ?_
      intro l
      exact (measurableSet_tailLabelSplit obs hc hsep l (named k)).preimage measurable_subtype_coe
    have hmed : Measurable fun x : X => named (Nat.find (ex x)) :=
      (measurable_of_countable named).comp (measurable_find ex htests)
    convert hmed using 1
    funext x
    change (if h : ∃ k, ok x (stage x n) k then named (Nat.find h) else dflt) = _
    rw [dif_pos (ex x)]
  have hstage (n : ℕ) : Measurable fun x : X => stage x n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun p : Q × L => p.1 :: p.2)).comp
        ((hstep n ih).prodMk ih)
  have hdrop (n : ℕ) : Measurable fun x : X => dropped x n :=
    (measurable_of_countable (fun p : Q × L => (p.1.1, !p.1.2) :: p.2)).comp
      ((hstep n (hstage n)).prodMk (hstage n))
  have select_eq {x y : X} (he : K x = K y) (l : L) (hx : ∃ k, ok x l k)
      (hy : ∃ k, ok y l k) : select x l = select y l := by
    have hk (k : ℕ) : ok x l k ↔ ok y l k := by
      change labelSplit obs (K x) l (named k) ↔ labelSplit obs (K y) l (named k)
      rw [he]
    have hfind := least_index_eq_of_iff hx hy hk
    change (if h : ∃ k, ok x l k then named (Nat.find h) else dflt) =
      (if h : ∃ k, ok y l k then named (Nat.find h) else dflt)
    rw [dif_pos hx, dif_pos hy, hfind]
  have stages_eq {x y : X} (he : K x = K y) (n : ℕ) : stage x n = stage y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change select x (stage x n) :: stage x n = select y (stage y n) :: stage y n
      have hx := exists_ok x _ (good x n)
      have hy : ∃ k, ok y (stage x n) k := ih.symm ▸ exists_ok y _ (good y n)
      rw [← ih, select_eq he (stage x n) hx hy]
  have picks_eq {x y : X} (he : K x = K y) (n : ℕ) : pick x n = pick y n := by
    let es := stages_eq he n
    change select x (stage x n) = select y (stage y n)
    have hx := exists_ok x _ (good x n)
    have hy : ∃ k, ok y (stage x n) k := es.symm ▸ exists_ok y _ (good y n)
    rw [← es, select_eq he (stage x n) hx hy]
  have drops_eq {x y : X} (he : K x = K y) (n : ℕ) : dropped x n = dropped y n := by
    change ((pick x n).1, !(pick x n).2) :: stage x n =
      ((pick y n).1, !(pick y n).2) :: stage y n
    rw [picks_eq he n, stages_eq he n]
  have kept (x : X) (n m : ℕ) (hnm : n < m) : pick x n ∈ stage x m := by
    induction m with
    | zero => omega
    | succ m ih =>
      change pick x n ∈ pick x m :: stage x m
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnm) with hn | he
      · exact List.mem_cons_of_mem _ (ih hn)
      · subst m
        exact List.mem_cons_self
  have exclusive (x : X) {n m : ℕ}
      (hn : x.val ∈ probeCylinder obs (dropped x n))
      (hm : x.val ∈ probeCylinder obs (dropped x m)) : n = m := by
    have impossible (i j : ℕ) (hij : i < j)
        (hi : x.val ∈ probeCylinder obs (dropped x i))
        (hj : x.val ∈ probeCylinder obs (dropped x j)) : False := by
      have h1 : obs (pick x i).1 x.val = !(pick x i).2 :=
        hi ((pick x i).1, !(pick x i).2) List.mem_cons_self
      have h2 : obs (pick x i).1 x.val = (pick x i).2 :=
        hj (pick x i) (List.mem_cons_of_mem _ (kept x i j hij))
      have oppose (b : Bool) : b ≠ !b := by
        cases b <;> decide
      exact oppose _ (h2.symm.trans h1)
    rcases lt_trichotomy n m with h | h | h
    · exact (impossible n m h hn hm).elim
    · exact h
    · exact (impossible m n h hm hn).elim
  let exited (x : X) (n : ℕ) := x.val ∈ probeCylinder obs (dropped x n)
  have hExit (n : ℕ) : MeasurableSet {x : X | exited x n} :=
    measurableSet_countable_choice_test (hdrop n) (fun l =>
      (probeCylinder_isClopen obs hc l).2.measurableSet.preimage measurable_subtype_coe)
  let task (x : X) (n : ℕ) := exited x n ∨ n = 0 ∧ ∀ j, ¬ exited x j
  have taskExists (x : X) : ∃ n, task x n := by
    by_cases h : ∃ n, exited x n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, fun n hn => h ⟨n, hn⟩⟩⟩
  let label (x : X) := Nat.find (taskExists x)
  have hlabel : Measurable label := by
    refine measurable_find taskExists fun n => ?_
    have hnone : MeasurableSet {x : X | ∀ j, ¬ exited x j} := by
      rw [show {x : X | ∀ j, ¬ exited x j} = ⋂ j, {x : X | exited x j}ᶜ by
        ext x; simp]
      exact MeasurableSet.iInter fun j => (hExit j).compl
    change MeasurableSet ({x : X | exited x n} ∪
      {x : X | n = 0 ∧ ∀ j, ¬ exited x j})
    refine (hExit n).union ?_
    by_cases eq : n = 0 <;> simp [eq, hnone]
  refine ⟨label, hlabel, ?_⟩
  intro x a j
  classical
  let n := Finset.univ.sup a
  have hU := probeCylinder_isClopen obs hc (dropped x j)
  obtain ⟨u, hu, hm⟩ := (tailOrbitLimit_hits_iff_cofinal x.val hU).mp (hit x j) n
  let z : X := ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩
  have kz : K z = K x := tailOrbitLimit_forward_eq x.val u
  have extz : exited z j := by
    change z.val ∈ probeCylinder obs (dropped z j)
    rw [drops_eq kz j]
    exact hm
  have same : label z = j := by
    have ws := Nat.find_spec (taskExists z)
    rcases ws with hw | hf
    · exact exclusive z hw extz
    · exact (hf.2 j extz).elim
  exact ⟨u, z, fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (hu i), rfl, same⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLabels

-- BEGIN COMPLETE MODULE ComparisonProof.FreshTable
section
                            
                                      
                                    
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A

private noncomputable def prescribe {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) : Prescription K A := by
  classical
  exact {
    used := old.used ∪ Finset.univ.image sites
    value := fun x => if h : ∃ i, sites i = x then labels (Classical.choose h) else old.value x
  }

private theorem prescribe_preserves {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hfresh : ∀ i, sites i ∉ old.used) :
    ∀ x ∈ old.used, x ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value x = old.value x := by
  classical
  intro x hx
  have h : ¬ ∃ i, sites i = x := by
    rintro ⟨i, rfl⟩
    exact hfresh i hx
  exact ⟨by simp [prescribe, hx], by simp [prescribe, h]⟩

private theorem prescribe_contains {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hinj : Function.Injective sites) (i : Fin r) :
    sites i ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value (sites i) = labels i := by
  classical
  have ex : ∃ j, sites j = sites i := ⟨i, rfl⟩
  have choose_eq : Classical.choose ex = i := hinj (Classical.choose_spec ex)
  exact ⟨by simp [prescribe], by simp [prescribe, ex, choose_eq]⟩

private theorem exists_fresh_index {K : Type*} {r : ℕ} (sites : ℕ → Fin r → K)
    (his : ∀ i, Function.Injective (fun n => sites n i))
    (used : Finset K) (bound : ℕ) :
    ∃ n ≥ bound, ∀ i, sites n i ∉ used := by
  classical
  let bad : Set ℕ := ⋃ i : Fin r, (fun n => sites n i) ⁻¹' (used : Set K)
  have hf : bad.Finite := by
    exact Set.finite_iUnion (fun i => used.finite_toSet.preimage (his i).injOn)
  let N := max bound (hf.toFinset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro i hi
  have hN : N ∈ bad := Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsup : N ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hN)
  have hn : hf.toFinset.sup id + 1 ≤ N := le_max_right _ _
  omega

set_option maxHeartbeats 600000 in
/-- Realize countably many requirements arbitrarily far along their rays.
Each request prescribes finitely many labels at distinct sites, with every
one of those sites visiting each fixed location at most once along the ray. -/
theorem exists_table_of_fresh_requests {K D A : Type*} [Countable D] [Nonempty A]
    {r : ℕ} (sites : D → ℕ → Fin r → K) (labels : D → Fin r → A)
    (distinct : ∀ d n, Function.Injective (sites d n))
    (injRay : ∀ d i, Function.Injective (fun n => sites d n i)) :
    ∃ read : K → A, ∀ d b, ∃ n ≥ b, ∀ i, read (sites d n i) = labels d i := by
  classical
  letI : Encodable D := Encodable.ofCountable D
  let dflt : A := Classical.choice (inferInstance : Nonempty A)
  let request : ℕ → Option (D × ℕ) := Encodable.decode
  let pick (state : Prescription K A) (q : D × ℕ) :=
    Classical.choose (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  have pick_ok (state : Prescription K A) (q : D × ℕ) :
      q.2 ≤ pick state q ∧ ∀ i, sites q.1 (pick state q) i ∉ state.used :=
    Classical.choose_spec (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  let advance (k : ℕ) (state : Prescription K A) : Prescription K A :=
    match request k with
    | none => state
    | some q => prescribe state (sites q.1 (pick state q)) (labels q.1)
  let stage : ℕ → Prescription K A := Nat.rec ⟨∅, fun _ => dflt⟩ advance
  have extend (k : ℕ) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage (k + 1)).used ∧ (stage (k + 1)).value x = (stage k).value x := by
    change x ∈ (advance k (stage k)).used ∧
      (advance k (stage k)).value x = (stage k).value x
    cases h : request k with
    | none => simp [advance, h, hx]
    | some q =>
      simpa [advance, h] using
        prescribe_preserves (stage k) (sites q.1 (pick (stage k) q)) (labels q.1)
          (pick_ok (stage k) q).2 x hx
  have stable {k l : ℕ} (hkl : k ≤ l) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage l).used ∧ (stage l).value x = (stage k).value x := by
    induction hkl with
    | refl => exact ⟨hx, rfl⟩
    | @step n hkn ih =>
      obtain ⟨hn, eq⟩ := ih
      obtain ⟨hn', eq'⟩ := extend n hn
      exact ⟨hn', eq'.trans eq⟩
  let read (x : K) : A :=
    if h : ∃ k, x ∈ (stage k).used then (stage (Classical.choose h)).value x else dflt
  have read_eq {k : ℕ} {x : K} (hx : x ∈ (stage k).used) :
      read x = (stage k).value x := by
    have hsome : ∃ i, x ∈ (stage i).used := ⟨k, hx⟩
    change (if h : ∃ i, x ∈ (stage i).used then (stage (Classical.choose h)).value x
      else dflt) = (stage k).value x
    rw [dif_pos hsome]
    let i := Classical.choose hsome
    have hi : x ∈ (stage i).used := Classical.choose_spec hsome
    exact (le_total k i).elim (fun h => (stable h hx).2) (fun h => (stable h hi).2.symm)
  refine ⟨read, ?_⟩
  intro d b
  let q : D × ℕ := (d, b)
  let k := Encodable.encode q
  have hk : request k = some q := Encodable.encodek q
  refine ⟨pick (stage k) q, (pick_ok (stage k) q).1, ?_⟩
  intro i
  obtain ⟨hi, hs⟩ := prescribe_contains (stage k)
    (sites d (pick (stage k) q)) (labels d) (distinct d _) i
  have hstage : stage (k + 1) =
      prescribe (stage k) (sites d (pick (stage k) q)) (labels d) := by
    change advance k (stage k) = _
    simp only [advance, hk]
    rfl
  have hmem : sites d (pick (stage k) q) i ∈ (stage (k + 1)).used := by
    rw [hstage]
    exact hi
  exact (read_eq (k := k + 1) hmem).trans (by rw [hstage]; exact hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FreshTable

-- BEGIN COMPLETE MODULE ComparisonProof.MarkerPack
section
                           
                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def markerHalf (m : ℕ) : ℕ := 2 * m + 1

def markerPeriod (m : ℕ) : ℕ := 2 * markerHalf m

def markerPayload {m : ℕ} (j : Fin m) : ℕ := markerHalf m + 1 + 2 * j.val

theorem markerPeriod_pos (m : ℕ) : 0 < markerPeriod m := by
  simp [markerPeriod, markerHalf]

theorem markerPayload_lt {m : ℕ} (j : Fin m) : markerPayload j < markerPeriod m := by
  have := j.isLt
  unfold markerPayload markerPeriod markerHalf
  omega

theorem markerPayload_injective (m : ℕ) : Function.Injective (@markerPayload m) := by
  intro i j h
  apply Fin.ext
  unfold markerPayload at h
  omega

/-- A run of ones, one mandatory zero, then isolated payload bits. -/
noncomputable def markerWord {m : ℕ} (word : Fin m → Bool) (r : ℕ) : Bool :=
  if r < markerHalf m then true
  else if h : ∃ j, r = markerPayload j then word (Classical.choose h)
  else false

theorem markerWord_ones {m : ℕ} (word : Fin m → Bool) {r : ℕ} (hr : r < markerHalf m) :
    markerWord word r = true := by
  simp [markerWord, hr]

theorem markerWord_separator {m : ℕ} (word : Fin m → Bool) :
    markerWord word (markerHalf m) = false := by
  have h : ¬ ∃ j : Fin m, markerHalf m = markerPayload j := by
    rintro ⟨j, hj⟩
    unfold markerPayload at hj
    omega
  simp [markerWord, h]

theorem markerWord_payload {m : ℕ} (word : Fin m → Bool) (j : Fin m) :
    markerWord word (markerPayload j) = word j := by
  have hnot : ¬ markerPayload j < markerHalf m := by
    unfold markerPayload
    omega
  have h : ∃ i : Fin m, markerPayload j = markerPayload i := ⟨j, rfl⟩
  rw [markerWord, if_neg hnot, dif_pos h]
  rw [← markerPayload_injective m (Classical.choose_spec h)]

theorem exists_phase_shift {P : ℕ} (hP : 0 < P) (a r : ℕ) (hr : r < P) :
    ∃ t : ℕ, t < P ∧ (t + a) % P = r := by
  let ar := a % P
  have ha : ar < P := Nat.mod_lt _ hP
  by_cases h : ar ≤ r
  · refine ⟨r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - ar < P by omega)]
    change (r - ar + ar) % P = r
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
  · refine ⟨P + r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show P + r - ar < P by omega)]
    change (P + r - ar + ar) % P = r
    have he : P + r - ar + ar = P + r := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

private theorem marker_phase_separation_ordered (m a b : ℕ)
    (hab : a % markerPeriod m < b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  let P := markerPeriod m
  let L := markerHalf m
  let δ := b % P - a % P
  have hP : 0 < P := markerPeriod_pos m
  have eP : P = 2 * L := rfl
  have ha := Nat.mod_lt a hP
  have hb := Nat.mod_lt b hP
  have hδ : 0 < δ := Nat.sub_pos_of_lt hab
  have hδP : δ < P := lt_of_le_of_lt (Nat.sub_le ..) hb
  have eδ : a % P + δ = b % P := by
    dsimp [δ]
    omega
  have mod_translate (t : ℕ) : (t + b) % P = ((t + a) % P + δ) % P := by
    calc
      (t + b) % P = (t + b % P) % P := (Nat.add_mod_mod t b P).symm
      _ = (t + (a % P + δ)) % P := by rw [eδ]
      _ = (t + a + δ) % P := by rw [← add_assoc, Nat.add_mod_eq_add_mod_right δ (Nat.add_mod_mod t a P)]
      _ = ((t + a) % P + δ) % P := (Nat.mod_add_mod (t + a) P δ).symm
  by_cases hle : δ ≤ L
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a (L - δ) (by omega)
    refine ⟨t, ht, Or.inl ⟨by change (t + a) % P < L; rw [hta]; omega, ?_⟩⟩
    change (t + b) % P = L
    rw [mod_translate, hta, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a L (by omega)
    refine ⟨t, ht, Or.inr ⟨hta, ?_⟩⟩
    change (t + b) % P < L
    rw [mod_translate, hta, Nat.add_mod_eq_ite]
    rw [Nat.mod_eq_of_lt (show L < P by omega), Nat.mod_eq_of_lt hδP]
    rw [if_pos (show P ≤ L + δ by omega)]
    omega

/-- Different phases force opposite bits at some common offset. -/
theorem marker_phase_separation (m a b : ℕ) (hab : a % markerPeriod m ≠ b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact marker_phase_separation_ordered m a b h
  · obtain ⟨t, ht, hh⟩ := marker_phase_separation_ordered m b a h
    exact ⟨t, ht, hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

def blockSite {d : ℕ} (axis : Fin d) (period : ℕ) (u : Quadrant d) (r : ℕ) : Quadrant d :=
  fun i => if i = axis then period * u i + r else u i

def blockBase {d : ℕ} (axis : Fin d) (period : ℕ) (a : Quadrant d) : Quadrant d :=
  fun i => if i = axis then a i / period else a i

theorem blockSite_axis {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r axis = P * u axis + r := by simp [blockSite]

theorem blockSite_other {d : ℕ} {axis i : Fin d} (hi : i ≠ axis) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r i = u i := by simp [blockSite, hi]

theorem blockSite_add {d : ℕ} (axis : Fin d) (P : ℕ) (u v : Quadrant d) (r s : ℕ) :
    blockSite axis P u r + blockSite axis P v s = blockSite axis P (u + v) (r + s) := by
  funext i
  change blockSite axis P u r i + blockSite axis P v s i = blockSite axis P (u + v) (r + s) i
  by_cases hi : i = axis
  · subst i
    simp only [blockSite_axis, Pi.add_apply, Nat.mul_add]
    omega
  · simp [blockSite, hi]

theorem blockBase_site {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    (u : Quadrant d) {r : ℕ} (hr : r < P) :
    blockBase axis P (blockSite axis P u r) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [blockBase, blockSite_axis, Nat.mul_add_div hP, Nat.div_eq_of_lt hr]
  · simp [blockBase, blockSite, hi]

theorem blockSite_decompose {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) :
    blockSite axis P (blockBase axis P u) (u axis % P) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simpa [blockSite_axis, blockBase, add_comm] using Nat.mod_add_div (u axis) P
  · simp [blockSite, blockBase, hi]

/-- Scale along one axis and pack a finite alphabet into binary markers. -/
noncomputable def markerPack {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d) : Bool :=
  markerWord (code (x (blockBase axis (markerPeriod m) u))) (u axis % markerPeriod m)

theorem markerPack_site {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d)
    {r : ℕ} (hr : r < markerPeriod m) :
    markerPack axis code x (blockSite axis (markerPeriod m) u r) = markerWord (code (x u)) r := by
  simp only [markerPack, blockSite_axis, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    blockBase_site axis (markerPeriod_pos m) u hr]

theorem markerPack_continuous {d m : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (axis : Fin d) (code : A → Fin m → Bool) : Continuous (markerPack axis code) :=
  continuous_pi fun u => (continuous_of_discreteTopology
    (f := fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (continuous_apply _)

theorem markerPack_measurable {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) (code : A → Fin m → Bool) :
    Measurable (markerPack axis code) :=
  measurable_pi_lambda _ fun u => (measurable_of_countable
    (fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (measurable_pi_apply _)

theorem markerPack_injective {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) :
    Function.Injective (markerPack axis code) := by
  intro x y h
  funext u
  apply hcode
  funext j
  have h' := congrFun h (blockSite axis (markerPeriod m) u (markerPayload j))
  simpa only [markerPack_site _ _ _ _ (markerPayload_lt j), markerWord_payload] using h'

theorem markerPack_forward {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    (x : Quadrant d → A) (a : Quadrant d) :
    forward (blockSite axis (markerPeriod m) a 0) (markerPack axis code x) =
      markerPack axis code (forward a x) := by
  funext u
  let P := markerPeriod m
  have hr := Nat.mod_lt (u axis) (markerPeriod_pos m)
  let b := blockBase axis P u
  let r := u axis % P
  have h : blockSite axis P b r = u := blockSite_decompose axis P u
  calc
    forward (blockSite axis P a 0) (markerPack axis code x) u =
      markerPack axis code x (blockSite axis P (b + a) r) := by
        change markerPack axis code x (u + blockSite axis P a 0) = _
        rw [← h, blockSite_add, add_zero]
    _ = markerWord (code (x (b + a))) r := markerPack_site axis code x (b + a) hr
    _ = markerPack axis code (forward a x) u := by
      exact (markerPack_site axis code (forward a x) b hr).symm.trans (congrArg _ h)

theorem markerPack_equal_phase {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    {x y : Quadrant d → A} {a b : Quadrant d}
    (h : forward a (markerPack axis code x) = forward b (markerPack axis code y)) :
    a axis % markerPeriod m = b axis % markerPeriod m := by
  classical
  by_contra hne
  obtain ⟨t, _, hphase⟩ := marker_phase_separation m (a axis) (b axis) hne
  let v : Quadrant d := fun i => if i = axis then t else 0
  have he := congrFun h v
  change markerPack axis code x (v + a) = markerPack axis code y (v + b) at he
  have ha : (v + a) axis = t + a axis := by simp [v]
  have hb : (v + b) axis = t + b axis := by simp [v]
  unfold markerPack at he
  rw [ha, hb] at he
  rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [markerWord_ones _ h1, h2, markerWord_separator] at he
    contradiction
  · rw [h1, markerWord_separator, markerWord_ones _ h2] at he
    contradiction

theorem markerPack_commonFuture_iff {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) (x y : Quadrant d → A) :
    CommonFuture (markerPack axis code x) (markerPack axis code y) ↔ CommonFuture x y := by
  classical
  constructor
  · rintro ⟨a, b, h⟩
    have same := markerPack_equal_phase axis code h
    let P := markerPeriod m
    obtain ⟨t, _, ht⟩ := exists_phase_shift (markerPeriod_pos m) (a axis) 0 (markerPeriod_pos m)
    let v : Quadrant d := fun i => if i = axis then t else 0
    have av : (a + v) axis % P = 0 := by simpa [v, add_comm] using ht
    have bv : (b + v) axis % P = 0 := by
      exact (Nat.add_mod_eq_add_mod_right (v axis) same.symm).trans av
    have hp := commonFuture_pad h v
    have ea := blockSite_decompose axis P (a + v)
    have eb := blockSite_decompose axis P (b + v)
    rw [av] at ea
    rw [bv] at eb
    rw [← ea, ← eb, markerPack_forward, markerPack_forward] at hp
    exact ⟨blockBase axis P (a + v), blockBase axis P (b + v), markerPack_injective axis hcode hp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨blockSite axis (markerPeriod m) a 0, blockSite axis (markerPeriod m) b 0,
      by rw [markerPack_forward, markerPack_forward, h]⟩

theorem markerPack_reduces {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) {code : A → Fin m → Bool}
    (hcode : Function.Injective code) :
    BorelReducible (ShiftRel d A) (ShiftRel d Bool) :=
  ⟨markerPack axis code, markerPack_measurable axis code,
    fun x y => (markerPack_commonFuture_iff axis hcode x y).symm⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.MarkerPack

-- BEGIN COMPLETE MODULE ComparisonProof.TwoTracks
section
                                 
                                 
                               
                              

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A binary word that separates any two shifted tracks arbitrarily far along every
positive arithmetic progression. -/
def SeparatingWord (word : ℕ → Bool) : Prop :=
  ∀ a b step : ℕ, a ≠ b → 0 < step → ∀ lower : ℕ,
    ∃ n ≥ lower, word (a + n * step) ≠ word (b + n * step)

private structure WordRequest where
  a : ℕ
  b : ℕ
  step : ℕ
  different : a ≠ b
  positive : 0 < step

private instance : Countable WordRequest := by
  let f (q : WordRequest) := (q.a, q.b, q.step)
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x
  cases y
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  subst_vars
  rfl

theorem exists_separatingWord : ∃ word : ℕ → Bool, SeparatingWord word := by
  let indices (q : WordRequest) (n : ℕ) (i : Fin 2) :=
    (if i = 0 then q.a else q.b) + n * q.step
  let labels (_ : WordRequest) (i : Fin 2) : Bool := decide (i = 0)
  have hslots (q : WordRequest) (n : ℕ) : Function.Injective (indices q n) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [indices] at h
      exact (q.different h).elim
    · simp [indices] at h
      exact (q.different h.symm).elim
    · rfl
  have hray (q : WordRequest) (i : Fin 2) : Function.Injective (fun n => indices q n i) := by
    intro n m h
    change (if i = 0 then q.a else q.b) + n * q.step =
      (if i = 0 then q.a else q.b) + m * q.step at h
    exact (Nat.mul_right_cancel q.positive (Nat.add_left_cancel h))
  obtain ⟨word, hword⟩ := exists_table_of_fresh_requests indices labels hslots hray
  refine ⟨word, ?_⟩
  intro a b step hab hs lower
  let q : WordRequest := ⟨a, b, step, hab, hs⟩
  obtain ⟨n, hn, h⟩ := hword q lower
  refine ⟨n, hn, ?_⟩
  have ha : word (a + n * step) = true := by simpa [q, indices, labels] using h 0
  have hb : word (b + n * step) = false := by simpa [q, indices, labels] using h 1
  rw [ha, hb]
  decide

def frontSite {d : ℕ} (u : Quadrant (d + 1)) : Quadrant d :=
  fun i => u i.castSucc

def lastSite {d : ℕ} (u : Quadrant (d + 1)) : ℕ :=
  u (Fin.last d)

def joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) : Quadrant (d + 1) :=
  Fin.snoc u n

@[simp] theorem frontSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    frontSite (joinSite u n) = u := by
  funext i
  simp [frontSite, joinSite]

@[simp] theorem lastSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    lastSite (joinSite u n) = n := by
  simp [lastSite, joinSite]

@[simp] theorem frontSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    frontSite (u + v) = frontSite u + frontSite v := rfl

@[simp] theorem lastSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    lastSite (u + v) = lastSite u + lastSite v := rfl

def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]

def cantorTwoTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Cantor)
    (u : Quadrant (d + 1)) : Bool × Bool :=
  (x (frontSite u) (bitSchedule (lastSite u)), word (lastSite u))

theorem cantorTwoTracks_continuous {d : ℕ} (word : ℕ → Bool) :
    Continuous (cantorTwoTracks (d := d) word) :=
  continuous_pi fun u => ((continuous_apply (bitSchedule (lastSite u))).comp
    (continuous_apply (frontSite u))).prodMk continuous_const

theorem cantorTwoTracks_recovers_crops {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) {x y : Quadrant d → Cantor} {a b : Quadrant (d + 1)}
    (h : forward a (cantorTwoTracks word x) = forward b (cantorTwoTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, cantorTwoTracks, Nat.add_comm] using e
  refine ⟨lastSame, ?_⟩
  funext u j
  obtain ⟨t, ht, hj⟩ := bitSchedule_unbounded j (lastSite a)
  have ha : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
  have hb : t - lastSite a + lastSite b = t := by simpa [lastSame] using ha
  have e := congrArg Prod.fst (congrFun h (joinSite u (t - lastSite a)))
  simpa only [forward, cantorTwoTracks, frontSite_add, lastSite_add,
    frontSite_joinSite, lastSite_joinSite, ha, hb, hj] using e

theorem cantorTwoTracks_commonFuture_iff {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) (x y : Quadrant d → Cantor) :
    CommonFuture (cantorTwoTracks word x) (cantorTwoTracks word y) ↔ CommonFuture x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨frontSite a, frontSite b, (cantorTwoTracks_recovers_crops hw h).2⟩
  · rintro ⟨a, b, h⟩
    refine ⟨joinSite a 0, joinSite b 0, ?_⟩
    funext u
    change cantorTwoTracks word x (u + joinSite a 0) = cantorTwoTracks word y (u + joinSite b 0)
    simp only [cantorTwoTracks, frontSite_add, frontSite_joinSite, lastSite_add, lastSite_joinSite,
      Nat.add_zero, Prod.mk.injEq, and_true]
    exact congrFun (congrFun h (frontSite u)) (bitSchedule (lastSite u))

def twoBitCode (pair : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then pair.1 else pair.2

theorem twoBitCode_injective : Function.Injective twoBitCode := by
  intro x y h
  exact Prod.ext (by simpa [twoBitCode] using congrFun h (0 : Fin 2))
    (by simpa [twoBitCode] using congrFun h (1 : Fin 2))

theorem cantorShift_to_successorBinary (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  have track : BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) (Bool × Bool)) :=
    ⟨cantorTwoTracks word, (cantorTwoTracks_continuous word).measurable,
      fun x y => (cantorTwoTracks_commonFuture_iff hw x y).symm⟩
  exact track.trans (markerPack_reduces (Fin.last d) twoBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.TwoTracks

-- BEGIN COMPLETE MODULE ComparisonProof.InfiniteProduct
section
                                  
                                

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def InfiniteCantorRel (d : ℕ) (x y : InfiniteTailOrbitArray d Cantor) : Prop :=
  CommonFuture x.val y.val

def infiniteTailForward {d : ℕ} {A : Type*} [TopologicalSpace A] (u : Quadrant d)
    (x : InfiniteTailOrbitArray d A) : InfiniteTailOrbitArray d A :=
  ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩

theorem infiniteTailForward_measurable {d : ℕ} {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (u : Quadrant d) : Measurable (infiniteTailForward (A := A) u) :=
  ((forward_measurable u).comp measurable_subtype_coe).subtype_mk

abbrev ThreeBits := Bool × Bool × Bool

def threeBitCode (a : ThreeBits) (i : Fin 3) : Bool :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

theorem threeBitCode_injective : Function.Injective threeBitCode := by
  intro x y he
  exact Prod.ext (by simpa [threeBitCode] using congrFun he (0 : Fin 3))
    (Prod.ext (by simpa [threeBitCode] using congrFun he (1 : Fin 3))
      (by simpa [threeBitCode] using congrFun he (2 : Fin 3)))

/-- The third track reads a parameter real at each vertical level.
Every bit of that real is visible beyond any spatial crop. -/
theorem infiniteCantorProduct_to_binary (d : ℕ) :
    BorelReducible (ProdRel (InfiniteCantorRel d) E1) (ShiftRel (d + 1) Bool) := by
  obtain ⟨label, labelMeas, occur⟩ := exists_cofinal_tailLabel
    (cantorArrayProbe (d := d)) cantorArrayProbe_continuous cantorArrayProbe_separates
  obtain ⟨word, hw⟩ := exists_separatingWord
  let X := InfiniteTailOrbitArray d Cantor × (ℕ → Cantor)
  let triple (p : X) (u : Quadrant (d + 1)) : ThreeBits :=
    ((cantorTwoTracks word p.1.val u).1, (cantorTwoTracks word p.1.val u).2,
      p.2 (lastSite u) (label (infiniteTailForward (frontSite u) p.1)))
  have hmeas : Measurable triple := by
    apply measurable_pi_lambda
    intro u
    have track : Measurable fun p : X => cantorTwoTracks word p.1.val u :=
      (measurable_pi_apply u).comp ((cantorTwoTracks_continuous word).measurable.comp
        (measurable_subtype_coe.comp measurable_fst))
    have idx : Measurable fun p : X => label (infiniteTailForward (frontSite u) p.1) :=
      labelMeas.comp ((infiniteTailForward_measurable (frontSite u)).comp measurable_fst)
    exact (measurable_fst.comp track).prodMk ((measurable_snd.comp track).prodMk
      (measurable_countable_eval ((measurable_pi_apply (lastSite u)).comp measurable_snd) idx))
  have main : BorelReducible (ProdRel (InfiniteCantorRel d) E1)
      (ShiftRel (d + 1) ThreeBits) := by
    refine ⟨triple, hmeas, ?_⟩
    intro x y
    constructor
    · rintro ⟨⟨a, b, hEq⟩, ⟨n, hn⟩⟩
      refine ⟨joinSite a n, joinSite b n, ?_⟩
      funext u
      have eq : forward (frontSite u + a) x.1.val = forward (frontSite u + b) y.1.val := by
        simpa only [forward_add_eq] using congrArg (forward (frontSite u)) hEq
      have labels : label (infiniteTailForward (frontSite u + a) x.1) =
          label (infiniteTailForward (frontSite u + b) y.1) :=
        congrArg label (Subtype.ext eq)
      have xy : x.1.val (frontSite u + a) = y.1.val (frontSite u + b) := congrFun hEq (frontSite u)
      have ab := hn (lastSite u + n) (Nat.le_add_left n (lastSite u))
      simp only [forward, triple, cantorTwoTracks, frontSite_add, lastSite_add,
        frontSite_joinSite, lastSite_joinSite, xy, labels, ab]
    · rintro ⟨a, b, hEq⟩
      have tracks : forward a (cantorTwoTracks word x.1.val) =
          forward b (cantorTwoTracks word y.1.val) := by
        funext u
        exact Prod.ext (congrArg (fun p : ThreeBits => p.1) (congrFun hEq u))
          (congrArg (fun p : ThreeBits => p.2.1) (congrFun hEq u))
      obtain ⟨vEq, hfront⟩ := cantorTwoTracks_recovers_crops hw tracks
      refine ⟨⟨frontSite a, frontSite b, hfront⟩, lastSite a, ?_⟩
      intro t ht
      funext j
      obtain ⟨s, z, hs, hz, hj⟩ := occur x.1 (frontSite a) j
      let u : Quadrant d := fun i => s i - frontSite a i
      have ha : u + frontSite a = s := funext fun i => Nat.sub_add_cancel (hs i)
      have crop : forward s x.1.val = forward (u + frontSite b) y.1.val := by
        rw [← ha, ← forward_add_eq, ← forward_add_eq, hfront]
      have hx : infiniteTailForward (u + frontSite a) x.1 = z :=
        Subtype.ext (by rw [ha, hz]; rfl)
      have hy : infiniteTailForward (u + frontSite b) y.1 = z :=
        Subtype.ext (crop.symm.trans hz.symm)
      have te : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
      have te' : t - lastSite a + lastSite b = t := by rwa [← vEq]
      have bit := congrArg (fun p : ThreeBits => p.2.2) (congrFun hEq (joinSite u (t - lastSite a)))
      simpa only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite,
        lastSite_joinSite, hx, hy, hj, te, te'] using bit
  exact main.trans (markerPack_reduces (Fin.last d) threeBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.InfiniteProduct

-- BEGIN COMPLETE MODULE ComparisonProof.PartitionGluing
section
                                
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem borelReducible_complement_split {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (P : Set X) (hP : MeasurableSet P)
    (same : ∀ x y, E x y → (x ∈ P ↔ y ∈ P)) :
    BorelReducible E (SumRel (fun x y : P => E x.val y.val)
      (fun x y : (Pᶜ : Set X) => E x.val y.val)) := by
  classical
  let split (x : X) : P ⊕ (Pᶜ : Set X) :=
    if hx : x ∈ P then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  refine ⟨split, ?_, ?_⟩
  · intro S hS
    have e : split ⁻¹' S =
        Subtype.val '' ((Sum.inl : P → P ⊕ (Pᶜ : Set X)) ⁻¹' S) ∪
        Subtype.val '' ((Sum.inr : (Pᶜ : Set X) → P ⊕ (Pᶜ : Set X)) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · intro hx
        by_cases hp : x ∈ P
        · exact Or.inl ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
        · exact Or.inr ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · simpa [split, x.property] using hx
        · have hp : (x : X) ∉ P := x.property
          simpa [split, hp] using hx
    rw [e]
    exact ((MeasurableEmbedding.subtype_coe hP).measurableSet_image.mpr
      (hS.preimage measurable_inl)).union
      ((MeasurableEmbedding.subtype_coe hP.compl).measurableSet_image.mpr
        (hS.preimage measurable_inr))
  · intro x y
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [split, hx, hy, SumRel]
    · exact fun h => hy ((same x y h).mp hx)
    · exact fun h => hx ((same x y h).mpr hy)

private def binaryTag {d : ℕ} (b : Bool) (x : Quadrant d → Bool) (v : Quadrant d) : Bool × Bool :=
  (b, x v)

private theorem binaryTag_related_iff {d : ℕ} (a b : Bool) (x y : Quadrant d → Bool) :
    CommonFuture (binaryTag a x) (binaryTag b y) ↔ a = b ∧ CommonFuture x y := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨congrArg Prod.fst (congrFun h 0), p, q,
      funext fun v => congrArg Prod.snd (congrFun h v)⟩
  · rintro ⟨rfl, p, q, h⟩
    exact ⟨p, q, funext fun v => congrArg (fun b => (a, b)) (congrFun h v)⟩

theorem binaryShift_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d Bool) := by
  let tag := Sum.elim (binaryTag (d := d) false) (binaryTag true)
  have htag (b : Bool) : Measurable (binaryTag (d := d) b) :=
    measurable_pi_lambda _ fun u => measurable_const.prodMk (measurable_pi_apply u)
  have h : BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d (Bool × Bool)) := by
    refine ⟨tag, (htag false).sumElim (htag true), ?_⟩
    intro x y
    cases x <;> cases y <;>
      simp [tag, ShiftRel, SumRel, binaryTag_related_iff]
  exact h.trans (markerPack_reduces axis twoBitCode_injective)

theorem tagged_partition_reduces {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {E : X → X → Prop} {F : Y → Y → Prop} (i : X → I)
    (fits : ∀ j, MeasurableSet {x | i x = j}) (invariant : ∀ x y, E x y → i x = i y)
    (reductions : ∀ j, BorelReducible (fun x y : {x // i x = j} => E x.val y.val) F)
    (tag : I → Y → Y) (htag : ∀ j, Measurable (tag j))
    (isolates : ∀ j k x y, F (tag j x) (tag k y) ↔ j = k ∧ F x y) :
    BorelReducible E F := by
  classical
  choose g hg hred using reductions
  let branch (j : I) (x : {x // i x = j}) := tag j (g j x)
  let f (x : X) := branch (i x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    have eq : f ⁻¹' S = ⋃ j : I, Subtype.val '' ((branch j) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨i x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨j, ⟨z, hz⟩, hm, rfl⟩
        subst j
        exact hm
    rw [eq]
    exact MeasurableSet.iUnion fun j => (MeasurableEmbedding.subtype_coe (fits j)).measurableSet_image.mpr
      (hS.preimage ((htag j).comp (hg j)))
  · intro x y
    have same {j k : I} (x' : {x // i x = j}) (y' : {x // i x = k}) (e : j = k) :
        E x'.val y'.val ↔ F (branch j x') (branch k y') := by
      subst k
      exact (hred j x' y').trans ((isolates j j _ _).trans (and_iff_right rfl)).symm
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (invariant x y h)).mp h
    · intro h
      have hj : i x = i y := ((isolates (i x) (i y) _ _).mp h).1
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ hj).mpr h


theorem countable_partition_to_cantorShift {d : ℕ} {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} (index : X → ℕ) (hindex : Measurable index)
    (invariant : ∀ x y, E x y → index x = index y)
    (branch : ∀ j, BorelReducible (fun x y : {x // index x = j} => E x.val y.val)
      (ShiftRel d Cantor)) :
    BorelReducible E (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let addTag (n : ℕ) (x : Quadrant d → Cantor) : Quadrant d → Cantor :=
    fun u => code (n, x u)
  refine tagged_partition_reduces index
    (fun j => (MeasurableSet.singleton j).preimage hindex) invariant branch addTag
    (fun j => measurable_pi_lambda _ fun u => hc.comp (measurable_const.prodMk
      (measurable_pi_apply u))) ?_
  intro j k x y
  constructor
  · rintro ⟨a, b, eq⟩
    have pairs (u : Quadrant d) : (j, x (u + a)) = (k, y (u + b)) :=
      hinj (congrFun eq u)
    exact ⟨congrArg Prod.fst (pairs 0), a, b, funext fun u => congrArg Prod.snd (pairs u)⟩
  · rintro ⟨rfl, a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg (fun z => code (j, z)) (congrFun eq u)⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.PartitionGluing

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsBasic
section
                                               
                                 
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def integralSite {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

@[simp] theorem integralSite_zero {d : ℕ} : integralSite (0 : Quadrant d) = 0 := rfl

@[simp] theorem integralSite_add {d : ℕ} (a b : Quadrant d) :
    integralSite (a + b) = integralSite a + integralSite b := by
  funext i
  change ((a i + b i : ℕ) : ℤ) = (a i : ℤ) + (b i : ℤ)
  norm_cast

theorem integralSite_injective (d : ℕ) :
    Function.Injective (@integralSite d) := fun a b h => funext fun i =>
  Int.ofNat_inj.mp (congrFun h i)

theorem signedCrop_eq_sub {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = integralSite a - integralSite b := rfl

theorem signedCrop_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference (a + p) (b + q) = cropDifference a b + cropDifference p q := by
  simp only [signedCrop_eq_sub, integralSite_add]
  abel

@[simp] theorem signedCrop_same {d : ℕ} (a : Quadrant d) :
    cropDifference a a = 0 := sub_self _

theorem signedCrop_swap {d : ℕ} (a b : Quadrant d) :
    cropDifference b a = -cropDifference a b := by
  simp [signedCrop_eq_sub]

theorem signedCrop_eq_zero_iff {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = 0 ↔ a = b := by
  rw [signedCrop_eq_sub, sub_eq_zero, (integralSite_injective d).eq_iff]

theorem signedCrop_eq_iff_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference a b = cropDifference p q ↔ a + q = p + b := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, sub_eq_sub_iff_add_eq_add,
    ← integralSite_add, ← integralSite_add, (integralSite_injective d).eq_iff]

theorem quadrantForward_add {d : ℕ} {A : Type u} (p q : Quadrant d) (x : Quadrant d → A) :
    forward p (forward q x) = forward (p + q) x := by
  funext v
  simp only [forward, add_assoc]

@[simp] theorem quadrantForward_zero {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    forward (0 : Quadrant d) x = x := by
  funext v
  simp [forward]

theorem measurable_quadrantForward {d : ℕ} {A : Type u} [MeasurableSpace A] (a : Quadrant d) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem quadrantFuture_trans {d : ℕ} {A : Type u} {x y z : Quadrant d → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨p, q, hpq⟩ := hyz
  refine ⟨p + a, b + q, ?_⟩
  rw [← quadrantForward_add, hab, quadrantForward_add, add_comm p b,
    ← quadrantForward_add, hpq, quadrantForward_add]

theorem quadrantFuture_symm {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := hxy
  exact ⟨b, a, hab.symm⟩

theorem quadrantFuture_shift {d : ℕ} {A : Type u} (x : Quadrant d → A) (a : Quadrant d) :
    CommonFuture x (forward a x) :=
  ⟨a, 0, (quadrantForward_zero _).symm⟩

/-- The subgroup of integral differences between two equal forward crops. -/
def periodGroup {d : ℕ} {A : Type u} (x : Quadrant d → A) : AddSubgroup (Fin d → ℤ) where
  carrier := {h | ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h}
  zero_mem' := ⟨0, 0, rfl, signedCrop_same 0⟩
  add_mem' := by
    rintro h k ⟨a, b, hab, rfl⟩ ⟨p, q, hpq, rfl⟩
    refine ⟨a + p, b + q, ?_, signedCrop_add _ _ _ _⟩
    rw [← quadrantForward_add, hpq, quadrantForward_add, add_comm a q,
      ← quadrantForward_add, hab, quadrantForward_add, add_comm q b]
  neg_mem' := by
    rintro h ⟨a, b, hab, rfl⟩
    exact ⟨b, a, hab.symm, signedCrop_swap _ _⟩

theorem mem_periodGroup {d : ℕ} {A : Type u} {x : Quadrant d → A} {h : Fin d → ℤ} :
    h ∈ periodGroup x ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h :=
  Iff.rfl

theorem periodGroup_forward {d : ℕ} {A : Type u} (x : Quadrant d → A) (s : Quadrant d) :
    periodGroup (forward s x) = periodGroup x := by
  ext h
  simp only [mem_periodGroup, quadrantForward_add]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a + s, b + s, hab, by simp [signedCrop_add]⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, ?_, rfl⟩
    simpa only [quadrantForward_add, add_comm s] using congrArg (forward s) hab

theorem periodGroup_eq_of_commonFuture {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (h : CommonFuture x y) : periodGroup x = periodGroup y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← periodGroup_forward x a, ← periodGroup_forward y b, hab]

theorem periodGroup_eq_bot_iff {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    periodGroup x = ⊥ ↔ HasFreeTranslates x := by
  constructor
  · intro h a b hab
    have ha : cropDifference a b ∈ periodGroup x := ⟨a, b, hab, rfl⟩
    exact (signedCrop_eq_zero_iff a b).mp (by simpa [h] using ha)
  · intro h
    apply le_antisymm _ bot_le
    rintro _ ⟨a, b, hab, rfl⟩
    rw [h hab, signedCrop_same]
    exact AddSubgroup.zero_mem _

theorem periodGroup_eq_iff_stratum {d : ℕ} {A : Type u} (P : AddSubgroup (Fin d → ℤ))
    (x : Quadrant d → A) :
    periodGroup x = P ↔ ∀ h, h ∈ P ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h := by
  constructor
  · rintro rfl h
    exact mem_periodGroup
  · intro h
    ext k
    exact (h k).symm

theorem measurableSet_periodGroup_mem {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | h ∈ periodGroup x} := by
  classical
  rw [show {x : Quadrant d → A | h ∈ periodGroup x} =
      ⋃ a : Quadrant d, ⋃ b : Quadrant d, {x | forward a x = forward b x} ∩
      {x | cropDifference a b = h} by
    ext x
    simp [mem_periodGroup]]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [show {x : Quadrant d → A | forward a x = forward b x} =
      ⋂ v : Quadrant d, {x | x (v + a) = x (v + b)} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e v => congrFun e v, fun e => funext e⟩]
  exact MeasurableSet.iInter fun v =>
    measurableSet_eq_fun (measurable_pi_apply (v + a)) (measurable_pi_apply (v + b))

theorem measurableSet_periodGroup_eq {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    MeasurableSet {x : Quadrant d → A | periodGroup x = P} := by
  classical
  rw [show {x : Quadrant d → A | periodGroup x = P} =
      ⋂ h : Fin d → ℤ, {x | h ∈ periodGroup x ↔ h ∈ P} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e h => e ▸ Iff.rfl, AddSubgroup.ext⟩]
  apply MeasurableSet.iInter
  intro h
  by_cases hh : h ∈ P
  · simpa only [hh, iff_true] using measurableSet_periodGroup_mem (A := A) h
  · simpa only [hh, iff_false] using (measurableSet_periodGroup_mem (A := A) h).compl

theorem countable_periodSubgroups (d : ℕ) : Countable (AddSubgroup (Fin d → ℤ)) := by
  classical
  let code (s : Finset (Fin d → ℤ)) :=
    (Submodule.span ℤ (s : Set (Fin d → ℤ))).toAddSubgroup
  have hcode : Function.Surjective code := by
    intro P
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian P.toIntSubmodule
    exact ⟨s, congrArg Submodule.toAddSubgroup hs⟩
  exact hcode.countable

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsBasic

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRational
section
                                   
                                      
                                              
                                         
                                         

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace HypersmoothCounterexamples.Comparisons

def rationalSite {d : ℕ} (x : Fin d → ℤ) : Fin d → ℚ := fun i => x i

@[simp] theorem rationalSite_zero {d : ℕ} :
    rationalSite (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [rationalSite]

theorem rationalSite_injective (d : ℕ) : Function.Injective (@rationalSite d) := by
  intro x y h
  funext i
  have hi : (x i : ℚ) = (y i : ℚ) := congrFun h i
  exact_mod_cast hi

@[simp] theorem rationalSite_nat_smul {d : ℕ} (N : ℕ) (z : Fin d → ℤ) :
    rationalSite (N • z) = (N : ℚ) • rationalSite z := by
  funext i
  change ((N • z i : ℤ) : ℚ) = (N : ℚ) * (z i : ℚ)
  simp

theorem exists_clearRationalSite {d : ℕ} (x : Fin d → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : Fin d → ℤ, (N : ℚ) • x = rationalSite z := by
  classical
  let N := ∏ i : Fin d, (x i).den
  have hpos : 0 < N := Finset.prod_pos fun i _ => (x i).den_pos
  have hdvd (i : Fin d) : (x i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using hdvd
  refine ⟨N, hpos, fun i => (x i).num * (k i : ℤ), ?_⟩
  funext i
  change (N : ℚ) * x i = (((x i).num * (k i : ℤ) : ℤ) : ℚ)
  have hden : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have hnum : x i * ((x i).den : ℚ) = (x i).num :=
    (eq_div_iff hden).mp (x i).num_div_den.symm
  rw [hk i]
  push_cast
  linear_combination (k i : ℚ) * hnum

noncomputable def rationalExtend {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ)) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin r → ℚ) where
  toFun x i := ∑ j, x j * (f (Pi.single j (1 : ℤ)) i : ℚ)
  map_add' x y := by
    funext i
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

theorem rationalExtend_rationalSite {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (z : Fin d → ℤ) :
    rationalExtend f (rationalSite z) = rationalSite (f z) := by
  classical
  have hsum : f z = ∑ j : Fin d, z j • f (Pi.single j (1 : ℤ)) := by
    calc
      f z = f (∑ j : Fin d, Pi.single j (z j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← map_zsmul]
        congr 1
        funext k
        by_cases h : k = j <;> simp [Pi.single_apply, h]
  funext i
  change (∑ j : Fin d, (z j : ℚ) * (f (Pi.single j (1 : ℤ)) i : ℚ)) = (f z i : ℚ)
  rw [hsum]
  simp [Finset.sum_apply, zsmul_eq_mul]

theorem rationalExtend_surjective {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hf : Function.Surjective f) : Function.Surjective (rationalExtend f) := by
  intro y
  obtain ⟨N, hN, z, hz⟩ := exists_clearRationalSite y
  obtain ⟨w, hw⟩ := hf z
  refine ⟨(N : ℚ)⁻¹ • rationalSite w, ?_⟩
  rw [map_smul, rationalExtend_rationalSite, hw, ← hz, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast hN.ne'

/-- The finite torsion factor and the free integral coordinates of a period quotient. -/
structure PeriodLatticeModel (D r : ℕ) (P : AddSubgroup (Fin D → ℤ)) where
  Torsion : Type
  [group : AddCommGroup Torsion]
  [finite : Finite Torsion]
  map : (Fin D → ℤ) →+ (Fin r → ℤ) × Torsion
  surjective : Function.Surjective map
  mem_ker : ∀ z, map z = 0 ↔ z ∈ P

attribute [instance] PeriodLatticeModel.group PeriodLatticeModel.finite

theorem periodLattice_rank_eq {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : periodQuotientRank D P = r := by
  let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨w, hw⟩ := L.surjective (z, 0)
    exact ⟨w, congrArg Prod.fst hw⟩
  let W := Submodule.span ℚ (rationalSite '' (P : Set (Fin D → ℤ)))
  have hk : LinearMap.ker (rationalExtend f) = W := by
    apply le_antisymm
    · intro x hx
      obtain ⟨N, hN, z, hNz⟩ := exists_clearRationalSite x
      have hz : f z = 0 := by
        apply rationalSite_injective r
        rw [← rationalExtend_rationalSite, ← hNz, map_smul, rationalSite_zero]
        exact smul_eq_zero_of_right _ (LinearMap.mem_ker.mp hx)
      letI : Fintype L.Torsion := Fintype.ofFinite _
      let M := Fintype.card L.Torsion
      have hM : 0 < M := Fintype.card_pos
      have hMz : M • z ∈ P := by
        apply (L.mem_ker _).mp
        rw [map_nsmul]
        exact Prod.ext (by change M • f z = 0; simp [hz]) card_nsmul_eq_zero
      have hmem : rationalSite (M • z) ∈ W := Submodule.subset_span ⟨M • z, hMz, rfl⟩
      rw [rationalSite_nat_smul, ← hNz, smul_smul] at hmem
      have hnz : (M : ℚ) * (N : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hM.ne') (by exact_mod_cast hN.ne')
      have hinv := W.smul_mem (((M : ℚ) * (N : ℚ))⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hinv
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [rationalExtend_rationalSite]
      have hfz : f z = 0 := congrArg Prod.fst ((L.mem_ker z).mpr hz)
      rw [hfz, rationalSite_zero]
  change Module.finrank ℚ ((Fin D → ℚ) ⧸ W) = r
  rw [← hk, (LinearMap.quotKerEquivOfSurjective _
    (rationalExtend_surjective f hsurj)).finrank_eq, Module.finrank_fin_fun]

theorem exists_periodLatticeModel (D : ℕ) (P : AddSubgroup (Fin D → ℤ)) :
    Nonempty (PeriodLatticeModel D (periodQuotientRank D P) P) := by
  classical
  let U := P.toIntSubmodule
  let G := (Fin D → ℤ) ⧸ U
  letI : Module.Finite ℤ (Fin D → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin D))
  letI : Module.Finite ℤ G := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  haveI : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨r, ι, hι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let F := ⨁ i : ι, ZMod (p i ^ e i)
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite F := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let split : G ≃+ (Fin r → ℤ) × F :=
    iso.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl _))
  let L : PeriodLatticeModel D r P := {
    Torsion := F
    map := split.toAddMonoidHom.comp U.mkQ.toAddMonoidHom
    surjective := split.surjective.comp U.mkQ_surjective
    mem_ker := fun z => by
      change split (U.mkQ z) = 0 ↔ z ∈ P
      rw [← split.map_zero, split.injective.eq_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl }
  rw [periodLattice_rank_eq L]
  exact ⟨L⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRational

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarks
section
                                   
                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodPositivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

def periodNegativePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (-h i).toNat

theorem signedCrop_positive_negative {d : ℕ} (h : Fin d → ℤ) :
    cropDifference (periodPositivePart h) (periodNegativePart h) = h := by
  funext i
  simp only [cropDifference, periodPositivePart, periodNegativePart]
  omega

theorem exists_diagonal_bound {d : ℕ} (a : Quadrant d) : ∃ n : ℕ, ∀ i, a i ≤ n :=
  ⟨Finset.univ.sup a, fun i => Finset.le_sup (Finset.mem_univ i)⟩

theorem isCofinal_add_iff {d : ℕ} (a : Quadrant d) (P : Quadrant d → Prop) :
    (IsCofinal fun v => P (a + v)) ↔ IsCofinal P := by
  constructor
  · intro h n
    obtain ⟨v, hv, hp⟩ := h n
    exact ⟨a + v, fun i => Nat.le_trans (hv i) (Nat.le_add_left _ _), hp⟩
  · intro h n
    obtain ⟨k, hk⟩ := exists_diagonal_bound a
    obtain ⟨u, hu, hp⟩ := h (n + k)
    have hs : a + (u - a) = u := by
      funext i
      change a i + (u i - a i) = u i
      exact Nat.add_sub_of_le (by have := hu i; have := hk i; omega)
    refine ⟨u - a, fun i => ?_, ?_⟩
    · change n ≤ u i - a i
      have := hu i
      have := hk i
      omega
    · change P (a + (u - a))
      rw [hs]
      exact hp

theorem disagrees_forward_iff {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (h : Fin d → ℤ) (u a : Quadrant d) :
    Disagrees (forward a x) h u ↔ Disagrees x h (a + u) := by
  change (x ((u + periodPositivePart h) + a) ≠ x ((u + periodNegativePart h) + a)) ↔
    (x ((a + u) + periodPositivePart h) ≠ x ((a + u) + periodNegativePart h))
  rw [show (u + periodPositivePart h) + a = a + u + periodPositivePart h by abel,
    show (u + periodNegativePart h) + a = a + u + periodNegativePart h by abel]

theorem isCofinal_disagrees_of_free {d : ℕ} {A : Type u} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hn : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hc
  let b : Quadrant d := fun _ => n
  have he : forward (periodPositivePart h + b) x = forward (periodNegativePart h + b) x := by
    funext v
    have hnv : ∀ i, n ≤ (v + b) i := fun i => Nat.le_add_left _ _
    have hnod := hc (v + b) hnv
    simp only [Disagrees, not_ne_iff] at hnod
    have he' : x ((v + b) + periodPositivePart h) = x ((v + b) + periodNegativePart h) := hnod
    change x (v + (periodPositivePart h + b)) = x (v + (periodNegativePart h + b))
    rw [show v + (periodPositivePart h + b) = (v + b) + periodPositivePart h by abel,
      show v + (periodNegativePart h + b) = (v + b) + periodNegativePart h by abel]
    exact he'
  have hz : periodPositivePart h = periodNegativePart h := add_right_cancel (hx he)
  apply hn
  rw [← signedCrop_positive_negative h, hz, signedCrop_same]

theorem hasCofinalLevelDisagreements_forward_iff {d : ℕ} {A : Type u}
    (x : Quadrant d → A) (L h : Fin d → ℤ) (a : Quadrant d) :
    HasCofinalLevelDisagreements (forward a x) L h ↔ HasCofinalLevelDisagreements x L h := by
  let c := NormalValue L (integralSite a)
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨c + m, (isCofinal_add_iff a _).mp ?_⟩
    unfold IsCofinal at hm ⊢
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hm n
    exact ⟨v, hv, by
      change NormalValue L (integralSite (a + v)) = c + m
      change NormalValue L (integralSite v) = m at hval
      rw [integralSite_add, normalValue_add, hval],
      (disagrees_forward_iff x h v a).mp hd⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - c, ?_⟩
    have hc := (isCofinal_add_iff a _).mpr hm
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hc n
    refine ⟨v, hv, ?_, (disagrees_forward_iff x h v a).mpr hd⟩
    change NormalValue L (integralSite (a + v)) = m at hval
    rw [integralSite_add, normalValue_add] at hval
    change NormalValue L (integralSite v) = m - c
    change c + NormalValue L (integralSite v) = m at hval
    omega

theorem hasCofinalLevelDisagreements_commonFuture_iff {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (L h : Fin d → ℤ) (hxy : CommonFuture x y) :
    HasCofinalLevelDisagreements x L h ↔ HasCofinalLevelDisagreements y L h := by
  obtain ⟨a, b, he⟩ := hxy
  rw [← hasCofinalLevelDisagreements_forward_iff x L h a,
    ← hasCofinalLevelDisagreements_forward_iff y L h b, he]

theorem measurableSet_disagrees {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (h : Fin d → ℤ) (u : Quadrant d) :
    MeasurableSet {x : Quadrant d → A | Disagrees x h u} :=
  (measurableSet_eq_fun (measurable_pi_apply (u + periodPositivePart h))
    (measurable_pi_apply (u + periodNegativePart h))).compl

theorem measurableSet_isCofinal {d : ℕ} {X : Type u} [MeasurableSpace X]
    {P : X → Quadrant d → Prop} (hP : ∀ u, MeasurableSet {x : X | P x u}) :
    MeasurableSet {x : X | IsCofinal (P x)} := by
  rw [show {x : X | IsCofinal (P x)} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x : X | ∀ i, n ≤ u i} ∩ {x : X | P x u} by
    ext x
    simp [IsCofinal]]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (hP u)

theorem measurableSet_hasCofinalLevelDisagreements {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (L h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} := by
  rw [show {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} =
      ⋃ m : ℤ, {x | IsCofinal fun u => NormalValue L (integralSite u) = m ∧ Disagrees x h u} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rfl]
  exact MeasurableSet.iUnion fun _ => measurableSet_isCofinal fun u =>
    (MeasurableSet.const _).inter (measurableSet_disagrees h u)

/-- The quadrant action restricted to the free arrays. Use as a local instance. -/
@[reducible] def periodFreeArrayAction (d : ℕ) (A : Type u) :
    AddAction (Quadrant d) (FreeArray d A) where
  vadd a x :=
    ⟨forward a x.val, (periodGroup_eq_bot_iff _).mp
      ((periodGroup_forward x.val a).trans ((periodGroup_eq_bot_iff _).mpr x.property))⟩
  zero_vadd x := Subtype.ext (quadrantForward_zero x.val)
  add_vadd a b x := Subtype.ext (quadrantForward_add a b x.val).symm

theorem periodFreeArrayAction_measurable {d : ℕ} {A : Type u} [MeasurableSpace A]
    (a : Quadrant d) :
    @Measurable (FreeArray d A) (FreeArray d A) _ _
      (fun x => @VAdd.vadd (Quadrant d) (FreeArray d A) (periodFreeArrayAction d A).toVAdd a x) :=
  ((measurable_quadrantForward a).comp measurable_subtype_coe).subtype_mk

theorem periodFreeArrayAction_free {d : ℕ} {A : Type u} (x : FreeArray d A) :
    Function.Injective
      (fun a : Quadrant d => @VAdd.vadd (Quadrant d) (FreeArray d A)
        (periodFreeArrayAction d A).toVAdd a x) :=
  fun _ _ h => x.property (congrArg Subtype.val h)

theorem measurableSet_hasFreeTranslates {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : Quadrant d → A | HasFreeTranslates x} := by
  simpa only [periodGroup_eq_bot_iff] using
    measurableSet_periodGroup_eq (A := A) (⊥ : AddSubgroup (Fin d → ℤ))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarks

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsCrop
section
                                   
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodDiagonal (d n : ℕ) : Quadrant d := fun _ => n

theorem quadrant_add_sub_of_le {d : ℕ} {a b : Quadrant d} (h : a ≤ b) :
    a + (b - a) = b := by
  funext i
  exact Nat.add_sub_of_le (h i)

theorem periodDiagonal_monotone (d : ℕ) : Monotone (periodDiagonal d) :=
  fun _ _ h _ => h

/-- Equal difference and enough padding convert a witnessing crop into any chosen pair. -/
theorem period_crop_eventually {d : ℕ} {A : Type u} {x : Quadrant d → A} {a b : Quadrant d}
    (h : cropDifference a b ∈ periodGroup x) :
    ∃ n : ℕ, ∀ m ≥ n,
      forward (a + periodDiagonal d m) x = forward (b + periodDiagonal d m) x := by
  obtain ⟨p, q, hpq, hh⟩ := h
  obtain ⟨N, hp⟩ := exists_diagonal_bound p
  refine ⟨N, fun m hm => ?_⟩
  let c := periodDiagonal d m
  have hle : p ≤ a + c := fun i => by
    change p i ≤ a i + m
    have := hp i
    omega
  let v := (a + c) - p
  have hav : p + v = a + c := quadrant_add_sub_of_le hle
  have hab : a + q = p + b := (signedCrop_eq_iff_add a b p q).mp hh.symm
  have hbv : q + v = b + c := by
    apply add_left_cancel (a := p)
    calc
      p + (q + v) = p + v + q := by abel
      _ = a + c + q := by rw [hav]
      _ = (a + q) + c := by abel
      _ = p + (b + c) := by rw [hab, add_assoc]
  rw [← hav, ← hbv, add_comm p v, add_comm q v,
    ← quadrantForward_add, ← quadrantForward_add, hpq]

/-- A nonzero pair representing the lattice congruence. -/
def PeriodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Set (Quadrant d × Quadrant d) :=
  {t | t ≠ 0 ∧ cropDifference t.1 t.2 ∈ P}

theorem finite_minimal_periodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    {t | Minimal (· ∈ PeriodPairs P) t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hab'
  exact hab (le_antisymm hab' (hb.2 ha.1 hab'))

theorem crop_of_minimal_periodPairs {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (n : ℕ) (c : Quadrant d := periodDiagonal d n)
    (hmin : ∀ t, Minimal (· ∈ PeriodPairs (periodGroup x)) t →
      forward (t.1 + c) x = forward (t.2 + c) x) :
    ∀ a b : Quadrant d, cropDifference a b ∈ periodGroup x →
      forward (a + c) x = forward (b + c) x := by
  have hPWO : (PeriodPairs (periodGroup x)).IsPWO :=
    Set.isPWO_univ_iff.mpr (inferInstance : WellQuasiOrderedLE (Quadrant d × Quadrant d)) |>.mono
      (Set.subset_univ _)
  letI : WellFoundedLT (Quadrant d × Quadrant d) :=
    WellQuasiOrderedLE.to_wellFoundedLT
  have H (t : Quadrant d × Quadrant d) : cropDifference t.1 t.2 ∈ periodGroup x →
      forward (t.1 + c) x = forward (t.2 + c) x := by
    refine wellFounded_lt.induction (C := fun t : Quadrant d × Quadrant d =>
      cropDifference t.1 t.2 ∈ periodGroup x →
        forward (t.1 + c) x = forward (t.2 + c) x) t ?_
    intro t ih
    ·
      intro ht
      by_cases hzero : t = 0
      · rw [hzero]
        rfl
      obtain ⟨q, hqt, hq⟩ := hPWO.exists_le_minimal ⟨hzero, ht⟩
      let s : Quadrant d × Quadrant d := (t.1 - q.1, t.2 - q.2)
      have eq₁ : q.1 + s.1 = t.1 := quadrant_add_sub_of_le hqt.1
      have eq₂ : q.2 + s.2 = t.2 := quadrant_add_sub_of_le hqt.2
      have hqs : q + s = t := Prod.ext eq₁ eq₂
      have hslt : s < t := by
        apply lt_of_le_of_ne
        · exact ⟨fun i => Nat.sub_le _ _, fun i => Nat.sub_le _ _⟩
        · intro hs
          have hz : q + t = 0 + t := by rw [← hs, hqs, zero_add, hs]
          exact hq.1.1 (add_right_cancel hz)
      have hsum : cropDifference q.1 q.2 + cropDifference s.1 s.2 =
          cropDifference t.1 t.2 := by
        rw [← signedCrop_add, eq₁, eq₂]
      have hsP : cropDifference s.1 s.2 ∈ periodGroup x := by
        have hp := (periodGroup x).sub_mem ht hq.1.2
        rw [← hsum, add_comm, add_sub_cancel_right] at hp
        exact hp
      have hqeq := hmin q hq
      have hseq := ih s hslt hsP
      calc
        forward (t.1 + c) x = forward s.1 (forward (q.1 + c) x) := by
          rw [quadrantForward_add, ← eq₁]
          congr 1
          abel
        _ = forward q.2 (forward (s.1 + c) x) := by
          rw [hqeq, quadrantForward_add, quadrantForward_add]
          congr 1
          abel
        _ = forward (t.2 + c) x := by
          rw [hseq, quadrantForward_add, ← eq₂, add_assoc]
  exact fun a b => H (a, b)

def PeriodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) : Prop :=
  ∀ a b : Quadrant d, cropDifference a b ∈ P →
    forward (a + periodDiagonal d n) x = forward (b + periodDiagonal d n) x

theorem exists_periodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    ∃ n, PeriodCropWorks x (periodGroup x) n := by
  classical
  let S := (finite_minimal_periodPairs (periodGroup x)).toFinset
  have hN (q : Quadrant d × Quadrant d) :
      Minimal (· ∈ PeriodPairs (periodGroup x)) q →
        ∃ n, ∀ m ≥ n, forward (q.1 + periodDiagonal d m) x =
          forward (q.2 + periodDiagonal d m) x :=
    fun h => period_crop_eventually h.1.2
  let N (q : Quadrant d × Quadrant d) := if h : Minimal (· ∈ PeriodPairs (periodGroup x)) q
    then (hN q h).choose else 0
  let n := S.sup N
  refine ⟨n, crop_of_minimal_periodPairs x n _ fun q hq => ?_⟩
  have hqS : q ∈ S := (Set.Finite.mem_toFinset _).mpr hq
  have hle : N q ≤ n := Finset.le_sup (f := N) hqS
  simp only [N, dif_pos hq] at hle
  exact (hN q hq).choose_spec _ hle

theorem measurableSet_periodCropWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | PeriodCropWorks x P n} := by
  rw [show {x : Quadrant d → A | PeriodCropWorks x P n} =
      ⋂ a : Quadrant d, ⋂ b : Quadrant d, ⋂ (_ : cropDifference a b ∈ P),
        ⋂ u : Quadrant d, {x | x (u + (a + periodDiagonal d n)) =
          x (u + (b + periodDiagonal d n))} by
    ext x
    simp only [PeriodCropWorks, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h a b hab u => congrFun (h a b hab) u, fun h a b hab => funext (h a b hab)⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

theorem periodStratum_exists_periodCropWorks {d : ℕ} {A : Type u}
    (P : AddSubgroup (Fin d → ℤ)) (x : PeriodStratum d A P) :
    ∃ n, PeriodCropWorks x.val P n := by
  have hP := (periodGroup_eq_iff_stratum P x.val).mpr x.property
  obtain ⟨n, hn⟩ := exists_periodCropWorks x.val
  exact ⟨n, fun a b h => hn a b (hP.symm ▸ h)⟩

noncomputable def canonicalPeriodDepth {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) : ℕ :=
  letI : ∀ n, Decidable (PeriodCropWorks x.val P n) := Classical.decPred _
  Nat.find (periodStratum_exists_periodCropWorks P x)

theorem canonicalPeriodDepth_spec {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) :
    PeriodCropWorks x.val P (canonicalPeriodDepth x) := by
  classical
  exact Nat.find_spec (periodStratum_exists_periodCropWorks P x)

theorem measurable_canonicalPeriodDepth {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    Measurable (canonicalPeriodDepth (P := P) (A := A)) := by
  classical
  exact measurable_find (periodStratum_exists_periodCropWorks P) fun n =>
    (measurableSet_periodCropWorks P n).preimage measurable_subtype_coe

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsCrop

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis
section
                                      
                                  
                                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

noncomputable def latticeAxisSign {r : ℕ} (i : Fin r) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun x j := if j = i then -x j else x j
  invFun y j := if j = i then -y j else y j
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h, add_comm]

theorem latticeAxisSign_single {r : ℕ} (i : Fin r) :
    latticeAxisSign i (Pi.single i (1 : ℤ)) = -Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [latticeAxisSign, h, Pi.single_apply]

/-- A nonzero lattice vector is a positive multiple of one vector in an integral basis. -/
theorem exists_lattice_basis_axis {r : ℕ} (w : Fin r → ℤ) (hw : w ≠ 0) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ),
      0 < k ∧ w = k • e (Pi.single i 1) := by
  classical
  let N := Submodule.span ℤ ({w} : Set (Fin r → ℤ))
  have hrank : Module.finrank ℤ N = 1 := by
    let s := LinearMap.toSpanSingleton ℤ (Fin r → ℤ) w
    have hs : Function.Injective s := by
      intro a b hab
      have he : (a - b) • w = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hw)
    let e := LinearEquiv.ofInjective s hs
    have h := e.finrank_eq
    rw [Module.finrank_self] at h
    rw [← LinearMap.span_singleton_eq_range] at h
    exact h.symm
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  have hn : n = 1 := by
    have h := Module.finrank_eq_card_basis snf.bN
    simpa only [hrank, Fintype.card_fin, eq_comm] using h
  subst n
  let wn : N := ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩
  let i : Fin r := snf.f 0
  let c : ℤ := snf.bN.repr wn 0 * snf.a 0
  have hrep : w = c • snf.bM i := by
    have v : snf.bN.repr wn 0 • snf.bN 0 = wn := by
      simpa using snf.bN.sum_repr wn
    have h := congrArg (fun x : N => x.val) v
    change snf.bN.repr wn 0 • (snf.bN 0 : Fin r → ℤ) = w at h
    rw [snf.snf, smul_smul] at h
    exact h.symm
  have hc : c ≠ 0 := fun h => hw (by simpa [h] using hrep)
  let e : (Fin r → ℤ) ≃+ (Fin r → ℤ) := snf.bM.equivFun.symm.toAddEquiv
  have he : e (Pi.single i 1) = snf.bM i := by
    change snf.bM.equivFun.symm (Pi.single i 1) = snf.bM i
    apply snf.bM.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [snf.bM.equivFun_self i]
    by_cases h : i = j <;> simp [Pi.single_apply, h, eq_comm]
  by_cases hpos : 0 < c
  · refine ⟨e, i, c.toNat, by omega, ?_⟩
    rw [he, ← natCast_zsmul, Int.toNat_of_nonneg hpos.le]
    exact hrep
  · have hneg : c < 0 := by omega
    refine ⟨(latticeAxisSign i).trans e, i, (-c).toNat, by omega, ?_⟩
    rw [AddEquiv.trans_apply, latticeAxisSign_single, map_neg, he, ← natCast_zsmul,
      Int.toNat_of_nonneg (by omega : 0 ≤ -c), smul_neg, neg_smul, neg_neg]
    exact hrep

noncomputable def latticeAxisSum {r : ℕ} (i : Fin r) (x : Fin r → ℤ) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, x j

theorem latticeAxisSum_add {r : ℕ} (i : Fin r) (x y : Fin r → ℤ) :
    latticeAxisSum i (x + y) = latticeAxisSum i x + latticeAxisSum i y := by
  simp [latticeAxisSum, Finset.sum_add_distrib]

noncomputable def latticeShear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    Fin r → ℤ :=
  fun j => if j = i then x j + c * latticeAxisSum i x else x j

theorem latticeAxisSum_shear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    latticeAxisSum i (latticeShear i c x) = latticeAxisSum i x := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [latticeShear, (Finset.mem_erase.mp hj).1]

/-- Add a multiple of the other coordinates to one coordinate. -/
noncomputable def latticeShearEquiv {r : ℕ} (i : Fin r) (c : ℤ) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun := latticeShear i c
  invFun := latticeShear i (-c)
  left_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  map_add' x y := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_add, Pi.add_apply]
      ring
    · simp [latticeShear, h]

theorem latticeShearEquiv_single_same {r : ℕ} (i : Fin r) (c : ℤ) :
    latticeShearEquiv i c (Pi.single i 1) = Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single i 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Pi.single_apply, (Finset.mem_erase.mp hj).1]
  funext j
  change latticeShear i c (Pi.single i 1) j = _
  simp [latticeShear, hz]

theorem latticeShearEquiv_single_other {r : ℕ} (i j : Fin r) (c : ℤ) (h : j ≠ i) :
    latticeShearEquiv i c (Pi.single j 1) = Pi.single j 1 + c • Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single j 1) = 1 := by
    unfold latticeAxisSum
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · intro hn
      exact (hn (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).elim
  funext k
  change latticeShear i c (Pi.single j 1) k = _
  by_cases hk : k = i
  · simp [latticeShear, hk, hz, Pi.single_apply, Ne.symm h, zsmul_eq_mul]
  · simp [latticeShear, hk, Pi.single_apply]

theorem integralSite_nsmul {d : ℕ} (n : ℕ) (a : Quadrant d) :
    integralSite (n • a) = n • integralSite a := by
  funext i
  change ((n • a i : ℕ) : ℤ) = n • (a i : ℤ)
  simp [nsmul_eq_mul]

theorem integralSite_positivePart_of_nonneg {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i, 0 ≤ z i) :
    integralSite (periodPositivePart z) = z := by
  funext i
  exact Int.toNat_of_nonneg (hz i)

theorem integralSite_positivePart_sub_negativePart {d : ℕ} (z : Fin d → ℤ) :
    integralSite (periodPositivePart z) - integralSite (periodNegativePart z) = z :=
  (signedCrop_eq_sub _ _).symm.trans (signedCrop_positive_negative z)

theorem exists_positive_site_nonzero {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ p : Quadrant D, (∀ i, 0 < p i) ∧ f (integralSite p) ≠ 0 := by
  let one := periodDiagonal D 1
  by_cases h : f (integralSite one) = 0
  · obtain ⟨z, hz⟩ := hf (Pi.single ⟨0, hr⟩ 1)
    have hn : f z ≠ 0 := by
      rw [hz]
      intro e
      have e0 := congrFun e (⟨0, hr⟩ : Fin r)
      simp at e0
    have e : f (integralSite (periodPositivePart z)) -
        f (integralSite (periodNegativePart z)) = f z := by
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
    by_cases hp : f (integralSite (periodPositivePart z)) = 0
    · refine ⟨one + periodNegativePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      intro hn'
      rw [hp, hn', sub_self] at e
      exact hn e.symm
    · refine ⟨one + periodPositivePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      exact hp
  · exact ⟨one, fun _ => Nat.zero_lt_one, h⟩

/-- A lattice basis whose columns are positive images after a common dilation.
One column has a representative that is strictly positive at every physical coordinate. -/
theorem exists_positive_lattice_basis {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ) (p : Quadrant D),
      0 < k ∧ (∀ j, 0 < p j) ∧ f (integralSite p) = k • e (Pi.single i 1) ∧
      ∀ j : Fin r, ∃ q : Quadrant D, f (integralSite q) = k • e (Pi.single j 1) := by
  classical
  obtain ⟨p, hp, hpn⟩ := exists_positive_site_nonzero hr f hf
  obtain ⟨e, i, k, hk, haxis⟩ := exists_lattice_basis_axis _ hpn
  have preimage (j : Fin r) : ∃ z, f z = k • e (Pi.single j 1) := hf _
  choose z hz using preimage
  let C := Finset.univ.sup (fun q : Fin r × Fin D => (z q.1 q.2).natAbs)
  let E := (latticeShearEquiv i C).trans e
  refine ⟨E, i, k, p, hk, hp, ?_, ?_⟩
  · simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis
  intro j
  by_cases hj : j = i
  · subst j
    exact ⟨p, by simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis⟩
  let y := z j + C • integralSite p
  have hy : ∀ a : Fin D, 0 ≤ y a := by
    intro a
    have hC : (z j a).natAbs ≤ C :=
      Finset.le_sup (f := fun q : Fin r × Fin D => (z q.1 q.2).natAbs) (Finset.mem_univ (j, a))
    have hCa : (C : ℤ) ≤ (C • integralSite p) a := by
      change (C : ℤ) ≤ (C : ℤ) * (p a : ℤ)
      exact_mod_cast Nat.le_mul_of_pos_right C (hp a)
    change 0 ≤ z j a + (C • integralSite p) a
    omega
  refine ⟨periodPositivePart y, ?_⟩
  rw [integralSite_positivePart_of_nonneg hy]
  change f (z j + C • integralSite p) =
    k • e (latticeShearEquiv i C (Pi.single j 1))
  rw [map_add, map_nsmul, hz, haxis, latticeShearEquiv_single_other i j C hj,
    map_add, map_zsmul, nsmul_add, natCast_zsmul]
  congr 1
  exact smul_comm C k _

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsExpansion
section
                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralSiteHom (d : ℕ) : Quadrant d →+ (Fin d → ℤ) where
  toFun := integralSite
  map_zero' := integralSite_zero
  map_add' := integralSite_add

def PeriodLatticeModel.site {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) × L.Torsion :=
  L.map.comp (integralSiteHom D)

def PeriodLatticeModel.proj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) :=
  (AddMonoidHom.fst _ _).comp L.site

theorem periodSite_eq_iff {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (a b : Quadrant D) :
    L.site a = L.site b ↔ cropDifference a b ∈ P := by
  rw [← sub_eq_zero, signedCrop_eq_sub, ← L.mem_ker, map_sub]
  rfl

theorem periodSite_difference_surj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (v : (Fin r → ℤ) × L.Torsion) :
    ∃ a b : Quadrant D, L.site a - L.site b = v := by
  obtain ⟨x, hx⟩ := L.surjective v
  refine ⟨periodPositivePart x, periodNegativePart x, ?_⟩
  change L.map (integralSite (periodPositivePart x)) -
    L.map (integralSite (periodNegativePart x)) = v
  rw [← map_sub, integralSite_positivePart_sub_negativePart, hx]

def periodBasisMap {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : Quadrant r →+ (Fin r → ℤ) :=
  e.toAddMonoidHom.comp (integralSiteHom r)

theorem periodBasisMap_injective {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) :
    Function.Injective (periodBasisMap e) :=
  e.injective.comp (integralSite_injective r)

theorem integralSite_single {r : ℕ} (i : Fin r) :
    integralSite (Pi.single i (1 : ℕ)) = Pi.single i (1 : ℤ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [integralSite]
  · simp [integralSite, hj]

theorem periodBasisMap_sum {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : Quadrant r) :
    periodBasisMap e q = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : q = ∑ j : Fin r, q j • Pi.single j (1 : ℕ) := by
    conv_lhs => rw [← Finset.univ_sum_single q]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp
    · simp [hv]
  calc
    periodBasisMap e q = periodBasisMap e (∑ j : Fin r, q j • Pi.single j (1 : ℕ)) := congrArg _ he
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_nsmul]
      change q j • e (integralSite (Pi.single j 1)) = _
      rw [integralSite_single]

/-- Enlarge the image monoid by the nonnegative basis vectors. -/
def periodExpansionMonoid {D r : ℕ} (f : Quadrant D →+ (Fin r → ℤ))
    (b : Quadrant r →+ (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {v | ∃ a q, v = f a + b q}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b', q, rfl⟩
    refine ⟨a + b', p + q, ?_⟩
    rw [map_add, map_add]
    abel

/-- Finite residues provide one conductor for all enlarged sites and torsion values. -/
theorem periodExpansion_conductor {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (k : ℕ) (hk : 0 < k) (column : Fin r → Quadrant D)
    (hcol : ∀ j, L.proj (column j) = k • e (Pi.single j 1)) :
    ∃ c : Quadrant D,
      ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
        ∃ v : Quadrant D, L.site v = L.site c + (w, f) := by
  classical
  letI : Fintype L.Torsion := Fintype.ofFinite _
  let R := (Fin r → Fin k) × L.Torsion
  let vec (z : R) : (Fin r → ℤ) × L.Torsion :=
    (periodBasisMap e (fun j => (z.1 j).val), z.2)
  choose pos neg hdecomp using fun z : R => periodSite_difference_surj L (vec z)
  let c : Quadrant D := ∑ z : R, neg z
  have coversRem (z : R) : ∃ v : Quadrant D, L.site v = L.site c + vec z := by
    have cle : neg z ≤ c := by
      intro i
      change neg z i ≤ (∑ y : R, neg y) i
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => Nat.zero_le (neg y i))
        (Finset.mem_univ z)
    have hc : neg z + (c - neg z) = c := quadrant_add_sub_of_le cle
    refine ⟨(c - neg z) + pos z, ?_⟩
    rw [map_add, ← hdecomp]
    have ht : L.site (neg z) + L.site (c - neg z) = L.site c := by
      rw [← map_add, hc]
    rw [← ht]
    abel
  refine ⟨c, ?_⟩
  intro w hw f
  change ∃ a q : _, w = L.proj a + periodBasisMap e q at hw
  obtain ⟨a, q, rfl⟩ := hw
  let p : Quadrant D := ∑ j, (q j / k) • column j
  let whole : Quadrant r := fun j => k * (q j / k)
  let rem : Fin r → Fin k := fun j => ⟨q j % k, Nat.mod_lt _ hk⟩
  have hq : q = whole + fun j => (rem j).val := by
    funext j
    change q j = k * (q j / k) + q j % k
    exact (Nat.div_add_mod (q j) k).symm
  have hp : L.proj p = periodBasisMap e whole := by
    change L.proj (∑ j, (q j / k) • column j) = periodBasisMap e whole
    rw [map_sum, periodBasisMap_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, hcol, smul_smul]
    change ((q j / k) * k) • e (Pi.single j 1) = (k * (q j / k)) • e (Pi.single j 1)
    rw [mul_comm]
  let z : R := (rem, f - (L.site (a + p)).2)
  have hsum : L.site (a + p) + vec z =
      (L.proj a + periodBasisMap e q, f) := by
    apply Prod.ext
    · change L.proj (a + p) + periodBasisMap e (fun j => (rem j).val) =
        L.proj a + periodBasisMap e q
      rw [map_add, hp, hq, map_add, add_assoc]
    · change (L.site (a + p)).2 + (f - (L.site (a + p)).2) = f
      abel
  obtain ⟨v, hv⟩ := coversRem z
  refine ⟨(a + p) + v, ?_⟩
  rw [map_add, hv, ← hsum]
  abel

/-- The enlarged monoid with its conductor and enough padding to align two given sites. -/
structure PeriodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) where
  e : (Fin r → ℤ) ≃+ (Fin r → ℤ)
  conductor : Quadrant D
  cover : ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
    ∃ v : Quadrant D, L.site v = L.site conductor + (w, f)
  align : ∀ s t : Quadrant D, ∃ a b : Quadrant r,
    periodBasisMap e a - periodBasisMap e b = L.proj s - L.proj t ∧
    periodBasisMap e b - L.proj t ∈ periodExpansionMonoid L.proj (periodBasisMap e)

theorem exists_periodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Nonempty (PeriodExpansion L) := by
  classical
  by_cases hr : 0 < r
  · let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨y, hy⟩ := L.surjective (z, 0)
      exact ⟨y, congrArg Prod.fst hy⟩
    obtain ⟨e, i, k, p, hk, hp, hpi, hcols⟩ := exists_positive_lattice_basis hr f hf
    choose column hcol using hcols
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e k hk column hcol
    refine ⟨⟨e, c, hc, ?_⟩⟩
    intro s t
    let prep := e.symm (L.proj s - L.proj t)
    let a₀ := periodPositivePart prep
    let b₀ := periodNegativePart prep
    have h₀ : periodBasisMap e a₀ - periodBasisMap e b₀ = L.proj s - L.proj t := by
      change e (integralSite a₀) - e (integralSite b₀) = _
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
      exact e.apply_symm_apply _
    obtain ⟨n, hn⟩ := exists_diagonal_bound t
    have ht : t ≤ n • p := fun j => by
      change t j ≤ n * p j
      exact (hn j).trans (Nat.le_mul_of_pos_right n (hp j))
    let q : Quadrant r := n • (k • Pi.single i 1)
    have hpad : periodBasisMap e q = L.proj (n • p) := by
      change periodBasisMap e (n • (k • Pi.single i 1)) = L.proj (n • p)
      simp only [map_nsmul]
      change n • k • e (integralSite (Pi.single i 1)) = n • f (integralSite p)
      rw [integralSite_single, hpi]
    refine ⟨a₀ + q, b₀ + q, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_right_eq_sub, h₀]
    · refine ⟨n • p - t, b₀, ?_⟩
      rw [map_add, hpad]
      have hw : L.proj t + L.proj (n • p - t) = L.proj (n • p) := by
        rw [← map_add, quadrant_add_sub_of_le ht]
      rw [← hw]
      abel
  · replace hr : r = 0 := by omega
    subst r
    let e := AddEquiv.refl (Fin 0 → ℤ)
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e 1 (by decide)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨⟨e, c, hc, fun _ _ => ⟨0, 0, Subsingleton.elim _ _, ?_⟩⟩⟩
    rw [show periodBasisMap e 0 - L.proj _ = 0 by exact Subsingleton.elim _ _]
    exact (periodExpansionMonoid L.proj (periodBasisMap e)).zero_mem

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsExpansion

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsNames
section
                                       
                                                               
                                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

open MeasureTheory

/-- Code a nonempty finite range by the least value of a Borel real embedding. -/
theorem exists_finiteRange_code (J : Type u) (Y : Type v) [Finite J] [Nonempty J]
    [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ c : (J → Y) → Cantor, Measurable c ∧
      (∀ a b, Set.range a = Set.range b → c a = c b) ∧
      ∀ a b, c a = c b → ∃ i j, a i = b j := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  let emb := embeddingReal Y
  have he := measurableEmbedding_embeddingReal Y
  let p (i : ℕ) (z : J → Y) : Prop := ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))
  have hex (z : J → Y) : ∃ i, p i z := by
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (Set.range z) emb (Set.finite_range _) (Set.range_nonempty _)
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := hg t
    exact ⟨i, fun j => hmin _ (Set.mem_range_self _)⟩
  let q (z : J → Y) := emb (z (g (Nat.find (hex z))))
  have hq : Measurable q := by
    refine Measurable.find (f := fun i z => emb (z (g i))) (p := p) ?_ ?_ hex
    · intro i
      exact he.measurable.comp (measurable_pi_apply _)
    · intro i
      change MeasurableSet {z : J → Y | ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (he.measurable.comp (measurable_pi_apply (g i)))
        (he.measurable.comp (measurable_pi_apply (g j)))
  have hmin (z : J → Y) (w : Y) (hw : w ∈ Set.range z) : q z ≤ emb w := by
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := hg t
    exact Nat.find_spec (hex z) j
  obtain ⟨code, hm, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  refine ⟨code ∘ q, hm.comp hq, ?_, ?_⟩
  · intro a b hab
    apply congrArg code
    apply le_antisymm
    · exact hmin a _ (hab.symm ▸ Set.mem_range_self _)
    · exact hmin b _ (hab ▸ Set.mem_range_self _)
  · intro a b h
    exact ⟨g (Nat.find (hex a)), g (Nat.find (hex b)), he.injective (hinj h)⟩

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

abbrev Mono (E : PeriodExpansion L) := periodExpansionMonoid L.proj (periodBasisMap E.e)

abbrev Site (E : PeriodExpansion L) := E.Mono × L.Torsion

def val : E.Site →+ (Fin r → ℤ) × L.Torsion where
  toFun s := (s.1.val, s.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_injective : Function.Injective E.val := by
  intro a b h
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.1) h
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.2) h

def fromQuadrant (a : Quadrant D) : E.Site :=
  (⟨L.proj a, ⟨a, 0, by simp⟩⟩, (L.site a).2)

@[simp] theorem val_fromQuadrant (a : Quadrant D) : E.val (E.fromQuadrant a) = L.site a := rfl

def atBasis (q : Quadrant r) (f : L.Torsion) : E.Site :=
  (⟨periodBasisMap E.e q, ⟨0, q, by simp⟩⟩, f)

@[simp] theorem val_atBasis (q : Quadrant r) (f : L.Torsion) :
    E.val (E.atBasis q f) = (periodBasisMap E.e q, f) := rfl

theorem atBasis_add (a b : Quadrant r) (s t : L.Torsion) :
    E.atBasis (a + b) (s + t) = E.atBasis a s + E.atBasis b t := by
  apply E.val_injective
  rw [map_add, val_atBasis, val_atBasis, val_atBasis, map_add]
  rfl

noncomputable def rep (s : E.Site) : Quadrant D :=
  (E.cover s.1.val s.1.property s.2).choose

theorem rep_spec (s : E.Site) : L.site (E.rep s) = L.site E.conductor + E.val s :=
  (E.cover s.1.val s.1.property s.2).choose_spec

noncomputable def label {A : Type u} (x : PeriodStratum D A P) (s : E.Site) : A :=
  x.val (E.rep s + periodDiagonal D (canonicalPeriodDepth x))

theorem label_spec {A : Type u} (x : PeriodStratum D A P) (s : E.Site) (a : Quadrant D)
    (h : L.site a = L.site E.conductor + E.val s) :
    E.label x s = x.val (a + periodDiagonal D (canonicalPeriodDepth x)) := by
  have hr : L.site (E.rep s) = L.site a := (E.rep_spec s).trans h.symm
  simpa only [label, forward, zero_add] using
    congrFun (canonicalPeriodDepth_spec x (E.rep s) a ((periodSite_eq_iff L _ _).mp hr)) 0

theorem measurable_label {A : Type u} [MeasurableSpace A] [MeasurableEq A] (s : E.Site) :
    Measurable (fun x : PeriodStratum D A P => E.label x s) := by
  classical
  exact Measurable.find (p := fun n (x : PeriodStratum D A P) => PeriodCropWorks x.val P n)
    (f := fun n (x : PeriodStratum D A P) => x.val (E.rep s + periodDiagonal D n))
    (fun n => (measurable_pi_apply (E.rep s + periodDiagonal D n)).comp measurable_subtype_coe)
    (fun n => (measurableSet_periodCropWorks (A := A) P n).preimage measurable_subtype_coe)
    (periodStratum_exists_periodCropWorks P)

def EqualTails {A : Type u} (x y : PeriodStratum D A P) (s t : E.Site) : Prop :=
  ∀ w : E.Site, E.label x (s + w) = E.label y (t + w)

theorem EqualTails.pad {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) (q : E.Site) : E.EqualTails x y (s + q) (t + q) := by
  intro v
  simpa only [add_assoc] using h (q + v)

theorem equalTails_of_same_crop {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D}
    (h : forward (a + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (b + periodDiagonal D (canonicalPeriodDepth y)) y.val) :
    E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  intro w
  have ha : L.site (a + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant a + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  have hb : L.site (b + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant b + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb]
  have he := congrFun h (E.rep w)
  simpa only [forward, add_assoc, add_left_comm] using he

theorem same_crop_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) :
    forward (E.rep s + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (E.rep t + periodDiagonal D (canonicalPeriodDepth y)) y.val := by
  funext w
  have ha : L.site (E.rep s + w) = L.site E.conductor + E.val (s + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have hb : L.site (E.rep t + w) = L.site E.conductor + E.val (t + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have he := h (E.fromQuadrant w)
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb] at he
  simpa only [forward, add_assoc, add_left_comm] using he

theorem self_of_equalTails {A : Type u} (x : PeriodStratum D A P) {s t : E.Site}
    (h : E.EqualTails x x s t) : s = t := by
  have he := E.same_crop_of_equalTails h
  have hp : cropDifference (E.rep s + periodDiagonal D (canonicalPeriodDepth x))
      (E.rep t + periodDiagonal D (canonicalPeriodDepth x)) ∈ P :=
    (x.property _).mpr ⟨_, _, he, rfl⟩
  rw [signedCrop_add, signedCrop_same, add_zero] at hp
  have hst := (periodSite_eq_iff L _ _).mpr hp
  rw [E.rep_spec, E.rep_spec] at hst
  exact E.val_injective (add_left_cancel hst)

theorem commonFuture_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) : CommonFuture x.val y.val :=
  ⟨_, _, E.same_crop_of_equalTails h⟩

theorem equalTails_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ a b : Quadrant D, E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  have hc := quadrantFuture_trans (quadrantFuture_symm
    (quadrantFuture_shift x.val (periodDiagonal D (canonicalPeriodDepth x))))
    (quadrantFuture_trans h (quadrantFuture_shift y.val (periodDiagonal D (canonicalPeriodDepth y))))
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, E.equalTails_of_same_crop (by simpa only [quadrantForward_add] using hab)⟩

end PeriodExpansion

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsNames

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsPadding
section
                                   
                                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function

universe u v w

/-- Keep the initial coordinates of a site. -/
def periodHead {r s : ℕ} (hrs : r ≤ s) (q : Quadrant s) : Quadrant r :=
  fun i => q (i.castLE hrs)

/-- Zero the initial coordinates, retaining the rest. -/
def periodTail {s : ℕ} (r : ℕ) (q : Quadrant s) : Quadrant s :=
  fun i => if r ≤ i.val then q i else 0

/-- Embed a site in the initial coordinates, filling the rest with zeros. -/
def periodExtend {r s : ℕ} (q : Quadrant r) : Quadrant s :=
  fun i => if h : i.val < r then q ⟨i.val, h⟩ else 0

@[simp] theorem periodHead_add {r s : ℕ} (hrs : r ≤ s) (a b : Quadrant s) :
    periodHead hrs (a + b) = periodHead hrs a + periodHead hrs b := rfl

@[simp] theorem periodTail_add {s : ℕ} (r : ℕ) (a b : Quadrant s) :
    periodTail r (a + b) = periodTail r a + periodTail r b := by
  funext i
  simp only [periodTail, Pi.add_apply]
  split <;> simp_all

@[simp] theorem periodHead_zero {r s : ℕ} (hrs : r ≤ s) :
    periodHead hrs (0 : Quadrant s) = 0 := rfl

@[simp] theorem periodTail_zero {s : ℕ} (r : ℕ) :
    periodTail r (0 : Quadrant s) = 0 := by
  funext i
  simp [periodTail]

@[simp] theorem periodHead_extend {r s : ℕ} (hrs : r ≤ s) (q : Quadrant r) :
    periodHead hrs (periodExtend (s := s) q) = q := by
  funext i
  simp [periodHead, periodExtend, i.isLt]

@[simp] theorem periodTail_extend {r s : ℕ} (q : Quadrant r) :
    periodTail r (periodExtend (s := s) q) = 0 := by
  funext i
  by_cases hi : r ≤ i.val
  · simp [periodTail, periodExtend, hi, not_lt.mpr hi]
  · simp [periodTail, hi]

theorem periodHead_tail_injective {r s : ℕ} (hrs : r ≤ s) {a b : Quadrant s}
    (h₁ : periodHead hrs a = periodHead hrs b) (h₂ : periodTail r a = periodTail r b) :
    a = b := by
  funext i
  by_cases hi : i.val < r
  · exact congrFun h₁ ⟨i.val, hi⟩
  · simpa [periodTail, Nat.le_of_not_gt hi] using congrFun h₂ i

section Padding

variable {r s : ℕ} {A : Type u} {C : Type v} {K : Type w}
variable {code : K × A × Quadrant s → C}

/-- Add a constant stratum tag and record the coordinates in the new axes. -/
def periodPad (hrs : r ≤ s) (code : K × A × Quadrant s → C) (k : K)
    (x : Quadrant r → A) (q : Quadrant s) : C :=
  code (k, x (periodHead hrs q), periodTail r q)

theorem periodPad_crop {hrs : r ≤ s} (hcode : Injective code)
    {k l : K} {x y : Quadrant r → A} {a b : Quadrant s}
    (h : forward a (periodPad hrs code k x) = forward b (periodPad hrs code l y)) :
    k = l ∧ periodTail r a = periodTail r b ∧
    forward (periodHead hrs a) x = forward (periodHead hrs b) y := by
  have h0 := hcode (congrFun h 0)
  refine ⟨congrArg Prod.fst h0, ?_, ?_⟩
  · have htail : periodTail r (0 + a) = periodTail r (0 + b) :=
      congrArg (fun t : K × A × Quadrant s => t.2.2) h0
    simpa only [zero_add] using htail
  · funext v
    have hlabel : x (periodHead hrs (periodExtend v + a)) =
        y (periodHead hrs (periodExtend v + b)) :=
      congrArg (fun t : K × A × Quadrant s => t.2.1) (hcode (congrFun h (periodExtend v)))
    simpa only [periodHead_add, periodHead_extend, forward] using hlabel

theorem periodPad_free {hrs : r ≤ s} (hcode : Injective code) (k : K)
    {x : Quadrant r → A} (hx : HasFreeTranslates x) :
    HasFreeTranslates (periodPad hrs code k x) := by
  intro a b h
  obtain ⟨_, htail, hhead⟩ := periodPad_crop hcode h
  exact periodHead_tail_injective hrs (hx hhead) htail

theorem commonFuture_periodPad_same {hrs : r ≤ s} (hcode : Injective code) (k : K)
    (x y : Quadrant r → A) :
    CommonFuture x y ↔ CommonFuture (periodPad hrs code k x) (periodPad hrs code k y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨periodExtend a, periodExtend b, ?_⟩
    funext v
    have hlabel := congrFun h (periodHead hrs v)
    simpa only [forward, periodPad, periodHead_add, periodHead_extend, periodTail_add,
      periodTail_extend, add_zero] using
        congrArg (fun c => code (k, c, periodTail r v)) hlabel
  · rintro ⟨a, b, h⟩
    exact ⟨periodHead hrs a, periodHead hrs b, (periodPad_crop hcode h).2.2⟩

theorem periodPad_tags_of_commonFuture {r' : ℕ} {hrs : r ≤ s} {hr's : r' ≤ s}
    (hcode : Injective code) {k l : K} {x : Quadrant r → A} {y : Quadrant r' → A}
    (h : CommonFuture (periodPad hrs code k x) (periodPad hr's code l y)) : k = l := by
  obtain ⟨a, b, hab⟩ := h
  exact congrArg Prod.fst (hcode (congrFun hab 0))

theorem measurable_periodPad [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace C]
    {hrs : r ≤ s} (hcode : Measurable code) (k : K) :
    Measurable (periodPad hrs code k) := by
  apply measurable_pi_lambda
  intro q
  exact hcode.comp (measurable_const.prodMk
    ((measurable_pi_apply (periodHead hrs q)).prodMk measurable_const))

end Padding

theorem periodQuotientRank_le (d : ℕ) (P : AddSubgroup (Fin d → ℤ)) :
    periodQuotientRank d P ≤ d := by
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) ≤ d
  omega

theorem periodQuotientRank_lt_of_ne_bot (d : ℕ) (P : AddSubgroup (Fin d → ℤ))
    (hP : P ≠ ⊥) : periodQuotientRank d P < d := by
  classical
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have hw : W ≠ ⊥ := by
    intro hw
    apply hP
    apply le_antisymm _ bot_le
    intro h hh
    have hcast : (fun i : Fin d => (h i : ℚ)) ∈ W :=
      Submodule.subset_span ⟨h, hh, rfl⟩
    have hzero : (fun i : Fin d => (h i : ℚ)) = 0 := by
      simpa [hw] using hcast
    change h = 0
    funext i
    have hi : (h i : ℚ) = 0 := congrFun hzero i
    exact_mod_cast hi
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hp : 0 < Module.finrank ℚ W := Module.finrank_pos
  have he := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at he
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) < d
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsPadding

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsGluing
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- The two reductions on any one fixed eventual-period stratum. -/
def PeriodRankReduces (D : ℕ) (A : Type u) [MeasurableSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : Prop :=
  let r := periodQuotientRank D P
  (r = 0 → Smooth (PeriodStratumRel D A P)) ∧
    (0 < r → BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor))

/-- Interpret a smooth classification as a free, zero-dimensional array. -/
theorem smooth_borelReducible_zero {X : Type u} [MeasurableSpace X]
    {E : X → X → Prop} (hE : Smooth E) :
    BorelReducible E (FreeShiftRel 0 Cantor) := by
  obtain ⟨f, hf, hrel⟩ := hE
  let g (x : X) : FreeArray 0 Cantor :=
    ⟨fun _ => f x, fun {_ _} _ => Subsingleton.elim _ _⟩
  refine ⟨g, (measurable_pi_lambda _ fun _ => hf).subtype_mk, ?_⟩
  intro x y
  rw [hrel]
  constructor
  · intro h
    exact ⟨0, 0, by funext q; exact h⟩
  · rintro ⟨a, b, h⟩
    exact congrFun h 0

/-- Glue Borel rank-stratum reductions using constant tags and the added site coordinates. -/
theorem glue_periodRanks {D s : ℕ} {X : Type u} {A : Type v}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A]
    (F : X → Quadrant D → A) (hF : Measurable F)
    (rankBound : ∀ x, periodQuotientRank D (periodGroup (F x)) ≤ s)
    (stratum : ∀ P, PeriodRankReduces D A P) :
    BorelReducible (fun x y => CommonFuture (F x) (F y)) (FreeShiftRel s Cantor) := by
  classical
  let Parent := AddSubgroup (Fin D → ℤ)
  letI : Countable Parent := countable_periodSubgroups D
  let Index := {P : Parent // periodQuotientRank D P ≤ s}
  let idx (x : X) : Index := ⟨periodGroup (F x), rankBound x⟩
  let fiber (p : Index) : Set X := {x | idx x = p}
  have hfiber (p : Index) : MeasurableSet (fiber p) := by
    change MeasurableSet {x | idx x = p}
    rw [show {x | idx x = p} = F ⁻¹' {z | periodGroup z = p.val} by
      ext x
      change idx x = p ↔ periodGroup (F x) = p.val
      refine ⟨congrArg Subtype.val, fun h => ?_⟩
      apply Subtype.ext
      exact h]
    exact (measurableSet_periodGroup_eq p.val).preimage hF
  obtain ⟨tag, htag⟩ := exists_injective_nat Index
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (ℕ × Cantor × Quadrant s)
  have branchExists (p : Index) :
      BorelReducible (fun x y : fiber p => CommonFuture (F x) (F y))
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
    have hP := stratum p.val
    have hP' : BorelReducible (PeriodStratumRel D A p.val)
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
      by_cases hp : periodQuotientRank D p.val = 0
      · have h := hP.1 hp
        rw [hp]
        exact smooth_borelReducible_zero h
      · exact hP.2 (Nat.pos_of_ne_zero hp)
    obtain ⟨g, hg, hrel⟩ := hP'
    let emb (x : fiber p) : PeriodStratum D A p.val :=
      ⟨F x, (periodGroup_eq_iff_stratum _ _).mp (congrArg Subtype.val x.property)⟩
    exact ⟨g ∘ emb, hg.comp (hF.comp measurable_subtype_coe).subtype_mk,
      fun x y => hrel (emb x) (emb y)⟩
  choose g hg hrel using branchExists
  let branch (p : Index) (x : fiber p) : FreeArray s Cantor :=
    ⟨periodPad p.property code (tag p) (g p x).val,
      periodPad_free hinj (tag p) (g p x).property⟩
  have hbranch (p : Index) : Measurable (branch p) :=
    ((measurable_periodPad hcode (tag p)).comp (measurable_subtype_coe.comp (hg p))).subtype_mk
  let f (x : X) : FreeArray s Cantor := branch (idx x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    rw [show f ⁻¹' t = ⋃ p : Index, Subtype.val '' ((branch p) ⁻¹' t) by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨idx x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨p, z, hz, rfl⟩
        obtain ⟨z, hzP⟩ := z
        subst p
        exact hz]
    exact MeasurableSet.iUnion fun p =>
      (MeasurableEmbedding.subtype_coe (hfiber p)).measurableSet_image.mpr ((hbranch p) ht)
  · have same {p q : Index} (x : fiber p) (y : fiber q) (h : p = q) :
        CommonFuture (F x) (F y) ↔ FreeShiftRel s Cantor (branch p x) (branch q y) := by
      subst q
      exact (hrel p x y).trans (commonFuture_periodPad_same hinj (tag p) _ _)
    intro x y
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (Subtype.ext (periodGroup_eq_of_commonFuture h))).mp h
    · intro h
      have htag' : tag (idx x) = tag (idx y) := periodPad_tags_of_commonFuture hinj h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (htag htag')).mpr h

theorem freeReplacement_of_periodRanks (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (cantorRank : ∀ D P, PeriodRankReduces D Cantor P)
    (arbitraryRank : ∀ D P, PeriodRankReduces D A P) :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) := by
  constructor
  · intro d _
    exact glue_periodRanks id measurable_id
      (fun x => periodQuotientRank_le d (periodGroup x)) (cantorRank d)
  · intro D hD
    have h := glue_periodRanks (X := NonfreeArray D A) (s := D - 1)
      Subtype.val measurable_subtype_coe (fun x => by
        have hp : periodGroup x.val ≠ ⊥ := fun e => x.property ((periodGroup_eq_bot_iff x.val).mp e)
        have hr := periodQuotientRank_lt_of_ne_bot D (periodGroup x.val) hp
        omega) (arbitraryRank D)
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨Subtype.val ∘ f, measurable_subtype_coe.comp hf, hr⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsGluing

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRank
section
                                   
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

noncomputable def orbitNames {A : Type u} (x : PeriodStratum D A P) (q : Quadrant r)
    (g : L.Torsion) (v : E.Site) : A :=
  E.label x (E.atBasis q g + v)

theorem orbitNames_range_of_equalTails {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant r} {s t : L.Torsion}
    (h : E.EqualTails x y (E.atBasis a s) (E.atBasis b t)) :
    Set.range (E.orbitNames x a) = Set.range (E.orbitNames y b) := by
  have incl {x' y' : PeriodStratum D A P} {a' b' : Quadrant r} {s' t' : L.Torsion}
      (h' : E.EqualTails x' y' (E.atBasis a' s') (E.atBasis b' t')) :
      Set.range (E.orbitNames x' a') ⊆ Set.range (E.orbitNames y' b') := by
    rintro _ ⟨z, rfl⟩
    refine ⟨t' + (z - s'), ?_⟩
    funext u
    have eq := (EqualTails.pad E h' (E.atBasis 0 (z - s'))) u
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero] at eq
    rw [show s' + (z - s') = z by abel] at eq
    exact eq.symm
  exact le_antisymm (incl h) (incl (fun u => (h u).symm))

/-- Alignment in the free lattice, with the remaining finite torsion lag. -/
theorem equalTails_at_basis_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ (a b : Quadrant r) (f : L.Torsion),
      E.EqualTails x y (E.atBasis a 0) (E.atBasis b f) := by
  obtain ⟨s, t, ht⟩ := E.equalTails_of_commonFuture h
  obtain ⟨a, b, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e b - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis a 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e a
      calc
        L.proj s + (periodBasisMap E.e b - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e b := by abel
        _ = periodBasisMap E.e a := by rw [← hdiff]; abel
    · change (L.site s).2 + -(L.site s).2 = 0
      exact add_neg_cancel _
  have hw₂ : E.fromQuadrant t + w = E.atBasis b ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e b
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E ht w
  rw [hw₁, hw₂] at hh
  exact ⟨a, b, _, hh⟩

end PeriodExpansion

/-- Names of expanded configurations in the free quotient coordinates. -/
theorem periodStratum_reduces_to_free {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor) := by
  obtain ⟨E⟩ := exists_periodExpansion L
  let X := PeriodStratum D A P
  let Z := E.Site → A
  obtain ⟨code, hcode, hcodeConst, hcodeReflect⟩ := exists_finiteRange_code L.Torsion Z
  let name (x : X) (q : Quadrant r) := code (E.orbitNames x q)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro q
    apply hcode.comp
    apply measurable_pi_lambda
    intro g
    apply measurable_pi_lambda
    intro u
    exact E.measurable_label (E.atBasis q g + u)
  have decode {x y : X} {a b : Quadrant r}
      (h : name x a = name y b) :
      ∃ s t, E.EqualTails x y (E.atBasis a s) (E.atBasis b t) := by
    obtain ⟨s, t, ht⟩ := hcodeReflect _ _ h
    exact ⟨s, t, fun u => congrFun ht u⟩
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b hab
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    have hs := E.self_of_equalTails x ht
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨a, b, g, htail⟩ := E.equalTails_at_basis_of_commonFuture h
    refine ⟨a, b, ?_⟩
    funext v
    change name x (v + a) = name y (v + b)
    apply hcodeConst
    apply E.orbitNames_range_of_equalTails
    have hv := PeriodExpansion.EqualTails.pad E htail (E.atBasis v 0)
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_comm a v, add_comm b v] at hv
    exact hv
  · rintro ⟨a, b, hab⟩
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    exact E.commonFuture_of_equalTails ht

/-- A fixed period stratum is smooth at rank zero and otherwise reduces to a free Cantor shift. -/
theorem periodRankReduction_proof
    (D : ℕ) (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P := by
  obtain ⟨L⟩ := exists_periodLatticeModel D P
  have hr := periodStratum_reduces_to_free L A
  constructor
  · intro hzero
    rw [hzero] at hr
    obtain ⟨f, hf, hrel⟩ := hr
    refine ⟨fun x => (f x).val 0, (measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp hf), ?_⟩
    intro x y
    rw [hrel]
    constructor
    · rintro ⟨a, b, h⟩
      have hh := congrFun h 0
      change (f x).val (0 + a) = (f y).val (0 + b) at hh
      rwa [Subsingleton.elim (0 + a) 0, Subsingleton.elim (0 + b) 0] at hh
    · intro h
      refine ⟨0, 0, ?_⟩
      funext w
      change (f x).val (w + 0) = (f y).val (w + 0)
      exact Subsingleton.elim (0 : Quadrant 0) (w + 0) ▸ h
  · intro _
    exact hr

/-- Padding and tagging combine all eventual-period strata into one free shift. -/
theorem freeReplacement_proof
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_of_periodRanks A (fun D P => periodRankReduction_proof D Cantor P)
    (fun D P => periodRankReduction_proof D A P)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRank

-- BEGIN COMPLETE MODULE Solutions.ComparisonPeriods
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem periodRankReduction (D : ℕ) (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P :=
  periodRankReduction_proof D A P

theorem freeReplacement (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_proof A

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonPeriods

-- BEGIN COMPLETE MODULE Solutions.ComparisonCantorProduct
section
                                    
                                      
                                      
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem cantorProductToBinary (d : ℕ) (hd : 1 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) := by
  let X := FreeArray d Cantor × (ℕ → Cantor)
  let E := ProdRel (FreeShiftRel d Cantor) E1
  let P : Set X := {p | (tailOrbitLimit p.1.val).Infinite}
  have hP : MeasurableSet P := by
    have hi := measurableSet_tailOrbitInfinite (cantorArrayProbe (d := d))
      cantorArrayProbe_continuous cantorArrayProbe_separates isClopen_univ
    simpa only [Set.inter_univ] using
      hi.preimage (measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : X → _)))
  have invariant (x y : X) (h : E x y) : x ∈ P ↔ y ∈ P := by
    change (tailOrbitLimit x.1.val).Infinite ↔ (tailOrbitLimit y.1.val).Infinite
    rw [tailOrbitLimit_commonFuture_eq h.1]
  have inf : BorelReducible (fun x y : P => E x.val y.val) (ShiftRel (d + 1) Bool) := by
    let g (x : P) : InfiniteTailOrbitArray d Cantor × (ℕ → Cantor) :=
      (⟨x.val.1.val, x.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : P => E x.val y.val)
        (ProdRel (InfiniteCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans (infiniteCantorProduct_to_binary d)
  have fin : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
      (ShiftRel (d + 1) Bool) := by
    classical
    let g (x : (Pᶜ : Set X)) : FiniteFreeCantor d × (ℕ → Cantor) :=
      (⟨x.val.1.val, Classical.not_not.mp x.property, x.val.1.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
        (ProdRel (FiniteFreeCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans ((finiteFreeProduct_to_cantor ⟨0, by omega⟩).trans
      (cantorShift_to_successorBinary d))
  exact (borelReducible_product_left E1 ((freeReplacement Cantor).1 d hd)).trans
    ((borelReducible_complement_split E P hP invariant).trans
      ((borelReducible_sum_map inf fin).trans (binaryShift_absorbs_sum (Fin.last d))))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE Solutions.ComparisonCantorProduct

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

open HypersmoothCounterexamples in
theorem solution
    (d : ℕ) (hd : 1 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.cantorProductToBinary
  | apply @HypersmoothCounterexamples.Comparisons.cantorProductToBinary <;> assumption

#print axioms solution
