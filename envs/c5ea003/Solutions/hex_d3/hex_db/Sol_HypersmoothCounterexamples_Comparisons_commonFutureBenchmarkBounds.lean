-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T15:57:27.072902+00:00
-- url     : https://prove2.me/submissions/464f3fa3-893b-4bf8-9a97-6ab3e499fa60

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Rat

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

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFoundations
section
                                                 
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem bench_actionRel_equivalence {d : ℕ} {X : Type*}
    [AddAction (Quadrant d) X] : Equivalence (ActionRel (d := d) (X := X)) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, e, h'⟩
    refine ⟨c + a, b + e, ?_⟩
    rw [add_vadd, h, ← add_vadd, add_comm c b, add_vadd, h', ← add_vadd]

theorem bench_actionRel_translate {d : ℕ} {X : Type*} [AddAction (Quadrant d) X]
    (a : Quadrant d) (x : X) : ActionRel (d := d) x (a +ᵥ x) :=
  ⟨a, 0, (zero_vadd (Quadrant d) (a +ᵥ x)).symm⟩

theorem bench_actionRel_cantor {d : ℕ} {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) (ShiftRel d Cantor) := by
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine ⟨fun x a => code (a +ᵥ x), measurable_pi_lambda _ (fun a => hcode.comp (hT a)), ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, funext (fun v => ?_)⟩
    change code ((v + a) +ᵥ x) = code ((v + b) +ᵥ y)
    rw [add_vadd, add_vadd, h]
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, hinj ?_⟩
    simpa [forward] using congrFun h (0 : Quadrant d)

theorem bench_eventualEq_equivalence {A : Type*} : Equivalence (@EventualEq A) := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨n, hn⟩
    exact ⟨n, fun k hk => (hn k hk).symm⟩
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk =>
      (hn k ((le_max_left n m).trans hk)).trans (hm k ((le_max_right n m).trans hk))⟩

theorem bench_measurableSet_eventualEq {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} := by
  classical
  have heq : {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, {p : (ℕ → A) × (ℕ → A) | p.1 k = p.2 k} := by
    ext p
    simp [EventualEq]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)

theorem bench_hypersmooth_iff_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} : Hypersmooth E ↔ BorelReducible E E1 := by
  constructor
  · rintro ⟨F, hF, hMono, hUnion⟩
    choose q hq hClass using hF
    refine ⟨fun x n => q n x, measurable_pi_lambda _ hq, fun x y => ?_⟩
    change E x y ↔ EventualEq (fun n => q n x) (fun n => q n y)
    rw [hUnion]
    constructor
    · rintro ⟨n, hn⟩
      have hm : Monotone (fun k => F k x y) :=
        monotone_nat_of_le_succ (fun k => hMono k x y)
      exact ⟨n, fun k hk => (hClass k x y).mp (hm hk hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (hClass n x y).mpr (hn n le_rfl)⟩
  · intro h
    apply hypersmooth_of_borelReducible h
    obtain ⟨code, hcode, hinj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
    refine ⟨fun n x y => ∀ k, n ≤ k → x k = y k, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro n
      refine ⟨fun x => code (fun k => x (n + k)), ?_, ?_⟩
      · exact hcode.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k)))
      · intro x y
        constructor
        · intro hxy
          exact congrArg code (funext (fun k => hxy _ (Nat.le_add_right _ _)))
        · intro hxy k hk
          simpa [Nat.add_sub_of_le hk] using congrFun (hinj hxy) (k - n)
    · intro n x y h k hk
      exact h k ((Nat.le_succ n).trans hk)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchFoundations

-- BEGIN COMPLETE MODULE ComparisonProof.BenchE3
section
                                       
                                             
                                                

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

/-! The product of countably many binary eventual-equality relations cannot be
covered by countably many closed relations after restriction to a dense Gdelta. -/

theorem bench_measurable_continuousOn_denseGdelta
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f : X → Y) (hf : Measurable f) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ContinuousOn f D := by
  classical
  have hB (B : countableBasis Y) :
      BaireMeasurableSet (f ⁻¹' (B : Set Y)) :=
    (hf (isOpen_of_mem_countableBasis B.property).measurableSet).baireMeasurableSet
  choose U hU hEq using fun B : countableBasis Y => (hB B).residualEq_isOpen
  have hAll : ∀ᶠ x in residual X, ∀ B : countableBasis Y,
      f x ∈ (B : Set Y) ↔ x ∈ U B :=
    eventually_countable_forall.2 fun B => Filter.eventuallyEq_set.mp (hEq B)
  obtain ⟨D, hDG, hDd, hD⟩ := eventually_residual.mp hAll
  refine ⟨D, hDG, hDd, (isBasis_countableBasis Y).continuousOn_iff.mpr ?_⟩
  intro B hB
  refine ⟨U ⟨B, hB⟩, hU _, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mp hxB, hxD⟩
  · rintro ⟨hxU, hxD⟩
    exact ⟨(hD x hxD ⟨B, hB⟩).mpr hxU, hxD⟩

private abbrev BinaryRows := ℕ → Cantor

private def finiteFlip (n : ℕ) : Cantor :=
  fun j => decide (j ∈ (Encodable.decode (α := Finset ℕ) n).getD ∅)

private theorem denseRange_finiteFlip : DenseRange finiteFlip := by
  classical
  intro b
  rw [mem_closure_iff]
  intro U hU hb
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (hU.mem_nhds hb)
    (fun _ : ℕ => false)
  let S : Finset ℕ := I.filter (fun j => b j = true)
  have hh : finiteFlip (Encodable.encode S) = I.piecewise b (fun _ => false) := by
    funext j
    unfold finiteFlip
    rw [Encodable.encodek]
    by_cases hj : j ∈ I
    · simp [Finset.piecewise, hj, S]
    · simp [Finset.piecewise, hj, S]
  exact ⟨finiteFlip (Encodable.encode S), hh ▸ hI, ⟨_, rfl⟩⟩

private def finiteFlips (c : ℕ → ℕ) : BinaryRows := fun i => finiteFlip (c i)

private theorem continuous_finiteFlips : Continuous finiteFlips :=
  continuous_pi (fun i => (continuous_of_discreteTopology (f := finiteFlip)).comp
    (continuous_apply i))

private def flipRows (b x : BinaryRows) : BinaryRows :=
  fun i j => (b i j).xor (x i j)

private theorem continuous_flipRows : Continuous (fun p : BinaryRows × BinaryRows =>
    flipRows p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have ha : Continuous (fun p : BinaryRows × BinaryRows => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hb : Continuous (fun p : BinaryRows × BinaryRows => p.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1.xor p.2)).comp
    (ha.prodMk hb)

private theorem flipRows_flipRows (b x : BinaryRows) : flipRows b (flipRows b x) = x := by
  funext i j
  change (b i j).xor ((b i j).xor (x i j)) = x i j
  cases b i j <;> cases x i j <;> rfl

private theorem flipRows_eq_iff (b x : BinaryRows) (i j : ℕ) :
    x i j = flipRows b x i j ↔ b i j = false := by
  unfold flipRows
  cases b i j <;> cases x i j <;> decide

private def flipPair (c x : BinaryRows) : BinaryRows × BinaryRows := (x, flipRows c x)

private theorem continuous_flipPair : Continuous (fun p : BinaryRows × BinaryRows =>
    flipPair p.1 p.2) :=
  continuous_snd.prodMk continuous_flipRows

private def flipPairHomeomorph {H : Type*} [TopologicalSpace H]
    (c : H → BinaryRows) (hc : Continuous c) : (H × BinaryRows) ≃ₜ (H × BinaryRows) where
  toFun p := (p.1, flipRows (c p.1) p.2)
  invFun p := (p.1, flipRows (c p.1) p.2)
  left_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  right_inv p := Prod.ext rfl (flipRows_flipRows (c p.1) p.2)
  continuous_toFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_flipRows.comp ((hc.comp continuous_fst).prodMk continuous_snd))

private def flipHomeomorph (b : BinaryRows) : BinaryRows ≃ₜ BinaryRows where
  toFun := flipRows b
  invFun := flipRows b
  left_inv := flipRows_flipRows b
  right_inv := flipRows_flipRows b
  continuous_toFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_flipRows.comp (continuous_const.prodMk continuous_id)

private theorem e3_flipPair (c : ℕ → ℕ) (x : BinaryRows) :
    E3 x (flipRows (finiteFlips c) x) := by
  intro i
  let S := (Encodable.decode (α := Finset ℕ) (c i)).getD ∅
  refine ⟨S.sup id + 1, fun j hj => (flipRows_eq_iff _ _ _ _).mpr ?_⟩
  change decide (j ∈ S) = false
  have hn : j ∉ S := fun hmem => by
    have hj' : j ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  simp [hn]

private theorem finiteFlips_boundary {U : Set (ℕ → ℕ)} {c : ℕ → ℕ}
    (hU : U ∈ 𝓝 c) :
    ∃ b ∈ closure (finiteFlips '' U), ∀ x, ¬ E3 x (flipRows b x) := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, W, hW, hWU⟩ := hU
  let b : BinaryRows := I.piecewise (finiteFlips c) (fun _ _ => true)
  refine ⟨b, ?_, ?_⟩
  · rw [mem_closure_iff]
    intro V hVo hbV
    have hx := hVo.mem_nhds hbV
    rw [nhds_pi, Filter.mem_pi'] at hx
    obtain ⟨J, Z, hZ, hZV⟩ := hx
    have hrow (i : ℕ) : ∃ n : ℕ, i ∈ J → finiteFlip n ∈ Z i := by
      by_cases hi : i ∈ J
      · obtain ⟨V', hV'Z, hV'o, hV'b⟩ := mem_nhds_iff.mp (hZ i)
        obtain ⟨y, hy, ⟨n, hny⟩⟩ :=
          (show Dense (Set.range finiteFlip) from denseRange_finiteFlip).inter_open_nonempty
            V' hV'o ⟨b i, hV'b⟩
        exact ⟨n, fun _ => by simpa [hny] using hV'Z hy⟩
      · exact ⟨0, fun h => False.elim (hi h)⟩
    choose g hg using hrow
    let z := I.piecewise c g
    have hzU : z ∈ U := hWU (by
      intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      simpa [z, Finset.piecewise, hi'] using mem_of_mem_nhds (hW i))
    have hzV : finiteFlips z ∈ V := hZV (by
      intro i hi
      by_cases hI : i ∈ I
      · simpa [b, z, finiteFlips, Finset.piecewise, hI] using mem_of_mem_nhds (hZ i)
      · simpa [z, finiteFlips, Finset.piecewise, hI] using hg i hi)
    exact ⟨_, hzV, ⟨z, hzU, rfl⟩⟩
  · intro x h
    let i := I.sup id + 1
    have hi : i ∉ I := fun hmem => by
      have hh : i ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    obtain ⟨k, hk⟩ := h i
    have hh := (flipRows_eq_iff b x i k).mp (hk k le_rfl)
    simp [b, hi] at hh

theorem bench_e3_no_denseGdelta_closed_cover {D : Set BinaryRows}
    (hDG : IsGδ D) (hDd : Dense D) {ι : Type*} [Countable ι]
    (C : ι → Set (BinaryRows × BinaryRows)) (hC : ∀ i, IsClosed (C i))
    (hcover : ∀ x ∈ D, ∀ y ∈ D, E3 x y ↔ ∃ i, (x, y) ∈ C i) : False := by
  let A := ℕ → ℕ
  let e := flipPairHomeomorph finiteFlips continuous_finiteFlips
  let D' : Set (A × BinaryRows) := Prod.snd ⁻¹' D ∩ e ⁻¹' (Prod.snd ⁻¹' D)
  have hDG₀ : IsGδ ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    isGδ_induced continuous_snd hDG
  have hDG' : IsGδ D' := hDG₀.inter (isGδ_induced e.continuous hDG₀)
  have hDd₀ : Dense ((Prod.snd : A × BinaryRows → BinaryRows) ⁻¹' D) :=
    hDd.preimage isOpenMap_snd
  have hDd' : Dense D' :=
    Dense.inter_of_Gδ hDG₀ (isGδ_induced e.continuous hDG₀)
      hDd₀ (hDd₀.preimage e.isOpenMap)
  let pullback : A × BinaryRows → BinaryRows × BinaryRows :=
    fun p => flipPair (finiteFlips p.1) p.2
  have hPullback : Continuous pullback := continuous_flipPair.comp
    ((continuous_finiteFlips.comp continuous_fst).prodMk continuous_snd)
  have hCover' : D' ⊆ ⋃ i, pullback ⁻¹' C i := by
    intro p hp
    obtain ⟨i, hi⟩ := (hcover p.2 hp.1 _ hp.2).mp (e3_flipPair p.1 p.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨p, hp⟩ := (hDG'.dense_iUnion_interior_of_closed hDd'
    (fun i => (hC i).preimage hPullback) hCover').nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨U, V, hUo, hpU, hVo, hpV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (isOpen_interior.mem_nhds hi)
  obtain ⟨b, hb, hbBad⟩ := finiteFlips_boundary (hUo.mem_nhds hpU)
  have hxDense : Dense (D ∩ (flipHomeomorph b) ⁻¹' D) :=
    Dense.inter_of_Gδ hDG (isGδ_induced (flipHomeomorph b).continuous hDG) hDd
      (hDd.preimage (flipHomeomorph b).isOpenMap)
  obtain ⟨x, hxV, hx⟩ := hxDense.inter_open_nonempty V hVo ⟨p.2, hpV⟩
  have hClosed : IsClosed ((fun c => flipPair c x) ⁻¹' C i) :=
    (hC i).preimage (continuous_flipPair.comp (continuous_id.prodMk continuous_const))
  have hSub : finiteFlips '' U ⊆ (fun c => flipPair c x) ⁻¹' C i := by
    rintro _ ⟨c, hc, rfl⟩
    have hInside : (c, x) ∈ interior (pullback ⁻¹' C i) :=
      hUV (show (c, x) ∈ U ×ˢ V from ⟨hc, hxV⟩)
    exact (interior_subset hInside : (c, x) ∈ pullback ⁻¹' C i)
  have hMem : (x, flipRows b x) ∈ C i :=
    (closure_minimal hSub hClosed) hb
  exact hbBad x ((hcover x hx.1 _ hx.2).mpr ⟨i, hMem⟩)

/-- No commuting finite family of Borel maps can have a common-future relation
above the countable power of binary eventual equality. -/
theorem bench_e3_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible E3 (ShiftRel d Cantor) := by
  rintro ⟨f, hf, hred⟩
  obtain ⟨D, hDG, hDd, hDc⟩ := bench_measurable_continuousOn_denseGdelta f hf
  let fD : D → Quadrant d → Cantor := fun x => f x.val
  have hfD : Continuous fD := continuousOn_iff_continuous_restrict.mp hDc
  let W := Quadrant d × Quadrant d
  let κ : D × D → BinaryRows × BinaryRows := Prod.map Subtype.val Subtype.val
  have hκ : Topology.IsInducing κ :=
    IsInducing.prodMap IsInducing.subtypeVal IsInducing.subtypeVal
  have closedKernel (a b : Quadrant d) : IsClosed
      {p : D × D | forward a (fD p.1) = forward b (fD p.2)} := by
    have hc (v : Quadrant d) : Continuous (forward (A := Cantor) v) :=
      continuous_pi (fun i => continuous_apply (i + v))
    exact isClosed_eq ((hc a).comp (hfD.comp continuous_fst))
      ((hc b).comp (hfD.comp continuous_snd))
  choose C hC hCeq using fun w : W => hκ.isClosed_iff.mp (closedKernel w.1 w.2)
  apply bench_e3_no_denseGdelta_closed_cover hDG hDd C hC
  intro x hx y hy
  have hmem (a b : Quadrant d) :
      (x, y) ∈ C (a, b) ↔ forward a (f x) = forward b (f y) :=
    Set.ext_iff.mp (hCeq (a, b)) (⟨x, hx⟩, ⟨y, hy⟩)
  exact (hred x y).trans ⟨fun ⟨a, b, h⟩ => ⟨(a, b), (hmem a b).mpr h⟩,
    fun ⟨⟨a, b⟩, h⟩ => ⟨a, b, (hmem a b).mp h⟩⟩

theorem bench_e3_not_borelReducible_action {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) :=
  fun h => bench_e3_not_borelReducible_shift d (h.trans (bench_actionRel_cantor hT))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchE3

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCategory
section
                              

set_option autoImplicit false

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

theorem bench_open_cylinder {α : ℕ → Type*} [∀ i, TopologicalSpace (α i)]
    {U : Set (∀ i, α i)} {x : ∀ i, α i} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W : ∀ i, Set (α i)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, x i ∈ W i) ∧ Set.pi (↑I) W ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, V, hv, hVU⟩ := h
  choose W hWV hWo hWx using fun i => mem_nhds_iff.mp (hv i)
  exact ⟨I, W, hWo, hWx, fun y hy => hVU (fun i hi => hWV i (hy i hi))⟩

private theorem open_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : IsOpen U) {V : Set Y} (hV : IsOpen V) :
    IsOpen {x | ∃ y ∈ V, (x, y) ∈ U} := by
  have heq : {x | ∃ y ∈ V, (x, y) ∈ U} = Prod.fst '' (U ∩ Prod.snd ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(x, y), ⟨hxy, hy⟩, rfl⟩
    · rintro ⟨⟨z, y⟩, ⟨hzy, hy⟩, rfl⟩
      exact ⟨y, hy, hzy⟩
  rw [heq]
  exact isOpenMap_fst _ (hU.inter (hV.preimage continuous_snd))

private theorem dense_exists_mem_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : Dense U) {V : Set Y} (hVo : IsOpen V) (hV : V.Nonempty) :
    Dense {x | ∃ y ∈ V, (x, y) ∈ U} := by
  refine dense_iff_inter_open.mpr ?_
  intro W hWo hW
  obtain ⟨x, hx⟩ := hW
  obtain ⟨y, hy⟩ := hV
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ :=
    hU.inter_open_nonempty (W ×ˢ V) (hWo.prod hVo) ⟨(x, y), hx, hy⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Kuratowski–Ulam in the direction used for sections of a residual set. -/
theorem bench_residual_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {P : X × Y → Prop} (hP : ∀ᶠ p in residual (X × Y), P p) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P (x, y) := by
  classical
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, ∀ B : countableBasis Y,
      ∃ y ∈ (B : Set Y), (x, y) ∈ (U : Set (X × Y)) := by
    apply eventually_countable_forall.mpr
    intro U
    apply eventually_countable_forall.mpr
    intro B
    exact residual_of_dense_open
      (open_exists_mem_pair (hSo U U.property)
        (isOpen_of_mem_countableBasis B.property))
      (dense_exists_mem_pair (hSd U U.property)
        (isOpen_of_mem_countableBasis B.property)
        (nonempty_of_mem_countableBasis B.property))
  filter_upwards [hAll] with x hx
  have hFiber (U : S) : {y : Y | (x, y) ∈ (U : Set (X × Y))} ∈ residual Y := by
    apply residual_of_dense_open
    · exact (hSo U U.property).preimage (continuous_const.prodMk continuous_id)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hyV⟩ := hVn
      obtain ⟨B, hB, _hyB, hBV⟩ :=
        (isBasis_countableBasis Y).exists_subset_of_mem_open hyV hVo
      obtain ⟨z, hzB, hzx⟩ := hx U ⟨B, hB⟩
      exact ⟨z, hBV hzB, hzx⟩
  have hAllFiber : ∀ᶠ y in residual Y, ∀ U : S, (x, y) ∈ (U : Set (X × Y)) :=
    eventually_countable_forall.mpr hFiber
  filter_upwards [hAllFiber] with y hy
  exact hS (by intro U hU; exact hy ⟨U, hU⟩)

theorem bench_preimage_residual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hOpen : IsOpenMap f)
    {P : Y → Prop} (hP : ∀ᶠ y in residual Y, P y) :
    ∀ᶠ x in residual X, P (f x) := by
  obtain ⟨S, hSo, hSd, hSc, hS⟩ := mem_residual_iff.mp hP
  letI : Countable S := hSc.to_subtype
  have hAll : ∀ᶠ x in residual X, ∀ U : S, f x ∈ (U : Set Y) :=
    eventually_countable_forall.mpr fun U =>
      residual_of_dense_open ((hSo U U.property).preimage hf)
        ((hSd U U.property).preimage hOpen)
  exact hAll.mono fun x hx => hS (by intro U hU; exact hx ⟨U, hU⟩)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCategory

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

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCube
section
                                    
                           

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev RealSeq := ℕ → ℝ
abbrev UnitCube := ℕ → Set.Icc (-1 : ℝ) 1

instance : Nonempty UnitCube :=
  ⟨fun _ => ⟨0, by norm_num⟩⟩

private instance : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace

theorem bench_unitCube_baire : BaireSpace UnitCube := inferInstance

def cubeVector (h : UnitCube) : RealSeq := fun i => (h i).val

theorem continuous_cubeVector : Continuous cubeVector :=
  continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

def cubeEndpoint (p : RealSeq × UnitCube) : RealSeq := p.1 + cubeVector p.2

theorem continuous_cubeEndpoint : Continuous cubeEndpoint :=
  continuous_fst.add (continuous_cubeVector.comp continuous_snd)

theorem isOpenMap_cubeEndpoint : IsOpenMap cubeEndpoint := by
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨x, h⟩, hp, rfl⟩
  obtain ⟨U, V, hUo, hx, _hVo, hh, hSub⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hp)
  let e := Homeomorph.addRight (cubeVector h)
  have hOpen : IsOpen (e '' U) := e.isOpenMap _ hUo
  refine mem_of_superset (hOpen.mem_nhds ?_) ?_
  · exact ⟨x, hx, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, h), hSub ⟨hz, hh⟩, rfl⟩

theorem cube_boundedDifference (p : RealSeq × UnitCube) :
    BoundedDifference p.1 (cubeEndpoint p) := by
  refine ⟨1, fun i => ?_⟩
  have hp : -1 ≤ (p.2 i).val ∧ (p.2 i).val ≤ 1 := (p.2 i).property
  change |p.1 i - (p.1 i + (p.2 i).val)| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2]

/-- On a rectangle of input points and bounded perturbations, a fixed crop
equation witnesses their common future throughout the continuity domain. -/
theorem bench_cube_crop_rectangle {d : ℕ}
    (f : RealSeq → Quadrant d → Cantor)
    (hRel : ∀ x y, BoundedDifference x y → ShiftRel d Cantor (f x) (f y))
    {D : Set RealSeq} (hDG : IsGδ D) (hDd : Dense D) (hf : ContinuousOn f D) :
    ∃ (U : Set RealSeq) (V : Set UnitCube) (x₀ : RealSeq) (h₀ : UnitCube)
      (a b : Quadrant d),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ h₀ ∈ V ∧
      ∀ x ∈ U, ∀ h ∈ V,
        x ∈ D → x + cubeVector h ∈ D →
          forward a (f x) = forward b (f (x + cubeVector h)) := by
  let W := {p : RealSeq × UnitCube | p.1 ∈ D ∧ cubeEndpoint p ∈ D}
  have hWG : IsGδ W := (isGδ_induced continuous_fst hDG).inter
    (isGδ_induced continuous_cubeEndpoint hDG)
  have hWD : Dense W := Dense.inter_of_Gδ (isGδ_induced continuous_fst hDG)
    (isGδ_induced continuous_cubeEndpoint hDG)
    (hDd.preimage isOpenMap_fst) (hDd.preimage isOpenMap_cubeEndpoint)
  let xW (p : W) : D := ⟨p.val.1, p.property.1⟩
  let yW (p : W) : D := ⟨cubeEndpoint p.val, p.property.2⟩
  have hxW : Continuous xW := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hyW : Continuous yW := (continuous_cubeEndpoint.comp continuous_subtype_val).subtype_mk _
  have hfD : Continuous (fun z : D => f z.val) := continuousOn_iff_continuous_restrict.mp hf
  have hClosed (a b : Quadrant d) : IsClosed
      {p : W | forward a (f p.val.1) = forward b (f (cubeEndpoint p.val))} :=
    isClosed_eq ((forward_continuous a).comp (hfD.comp hxW))
      ((forward_continuous b).comp (hfD.comp hyW))
  let Index := Quadrant d × Quadrant d
  choose C hC hCEq using fun u : Index =>
    Topology.IsInducing.subtypeVal.isClosed_iff.mp (hClosed u.1 u.2)
  have hWC : W ⊆ ⋃ i, C i := by
    intro p hp
    obtain ⟨a, b, hab⟩ := hRel p.1 (cubeEndpoint p) (cube_boundedDifference p)
    exact mem_iUnion.mpr ⟨(a, b),
      (Set.ext_iff.mp (hCEq (a, b)) (⟨p, hp⟩ : W)).mpr hab⟩
  obtain ⟨p, hp⟩ := (hWG.dense_iUnion_interior_of_closed hWD hC hWC).nonempty
  obtain ⟨⟨a, b⟩, hab⟩ := mem_iUnion.mp hp
  obtain ⟨U, V, hUo, hx, hVo, hh, hUV⟩ := mem_nhds_prod_iff'.mp
    (isOpen_interior.mem_nhds hab)
  refine ⟨U, V, p.1, p.2, a, b, hUo, hx, hVo, hh, fun x hx' h hh' hxD hyD => ?_⟩
  have hmem : (x, h) ∈ C (a, b) := interior_subset (hUV ⟨hx', hh'⟩)
  exact (Set.ext_iff.mp (hCEq (a, b)) (⟨(x, h), hxD, hyD⟩ : W)).mp hmem

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCube

-- BEGIN COMPLETE MODULE ComparisonProof.BenchTailPerturb
section
                                
                                     
                                     

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

def rationalVector (s : ℕ →₀ ℚ) : RealSeq := fun i => s i

theorem rationalVector_zero : rationalVector 0 = 0 := by
  ext i
  simp [rationalVector]

theorem rationalVector_add (t s : ℕ →₀ ℚ) :
    rationalVector (t + s) = rationalVector t + rationalVector s := by
  funext i
  simp [rationalVector]

def VanishesOn (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop := ∀ i ∈ I, s i = 0

theorem vanishesOn_nsmul {I : Finset ℕ} {s : ℕ →₀ ℚ} (hs : VanishesOn I s) (n : ℕ) :
    VanishesOn I (n • s) := by
  intro i hi
  simp [hs i hi]

theorem bench_rational_small_steps {I : Finset ℕ} {q : ℕ →₀ ℚ} (hq : VanishesOn I q) :
    ∃ (s : ℕ →₀ ℚ) (n : ℕ), VanishesOn I s ∧
      (∀ i, |rationalVector s i| ≤ 1) ∧ n • s = q := by
  classical
  have hqBound (i : ℕ) : ∃ n : ℕ, |(q i : ℝ)| ≤ n := exists_nat_ge _
  choose M hM using hqBound
  let N := q.support.sup M + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let s : ℕ →₀ ℚ := (N : ℚ)⁻¹ • q
  refine ⟨s, N, ?_, ?_, ?_⟩
  · intro i hi
    simp [s, hq i hi]
  · intro i
    by_cases hi : i ∈ q.support
    · have hb : |(q i : ℝ)| ≤ N := (hM i).trans (by
        exact_mod_cast (Finset.le_sup (f := M) hi).trans (Nat.le_succ _))
      have heq : rationalVector s i = (q i : ℝ) / N := by
        simp [s, rationalVector, div_eq_mul_inv, mul_comm]
      rw [heq, abs_div, abs_of_pos hNR]
      exact (div_le_one hNR).mpr hb
    · have hq0 : q i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [s, rationalVector, hq0]
  · ext i
    simp [s, nsmul_eq_mul, hNQ]

/-- Retain the finitely many selected coordinates of the first sequence. -/
def spliceTail (I : Finset ℕ) (x y : RealSeq) : RealSeq := I.piecewise x y

theorem continuous_spliceTail (I : Finset ℕ) :
    Continuous (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ I
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : RealSeq × RealSeq → RealSeq))
  · simpa [spliceTail, Finset.piecewise, h] using (continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : RealSeq × RealSeq → RealSeq))

private def spliceHomeo (I : Finset ℕ) : (RealSeq × RealSeq) ≃ₜ (RealSeq × RealSeq) where
  toFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  invFun p := (spliceTail I p.1 p.2, spliceTail I p.2 p.1)
  left_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  right_inv p := Prod.ext
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
    (funext fun i => by by_cases h : i ∈ I <;> simp [spliceTail, Finset.piecewise, h])
  continuous_toFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))
  continuous_invFun := (continuous_spliceTail I).prodMk
    ((continuous_spliceTail I).comp (continuous_snd.prodMk continuous_fst))

theorem isOpenMap_spliceTail (I : Finset ℕ) :
    IsOpenMap (fun p : RealSeq × RealSeq => spliceTail I p.1 p.2) :=
  isOpenMap_fst.comp (spliceHomeo I).isOpenMap

theorem bench_tail_generically_unbounded (I : Finset ℕ) (x : RealSeq) :
    ∀ᶠ y in residual RealSeq, ¬ BoundedDifference x (spliceTail I x y) := by
  classical
  have step (m : ℕ) : ∀ᶠ y in residual RealSeq,
      ∃ i, (m : ℝ) < |x i - spliceTail I x y i| := by
    let U : Set RealSeq := {y | ∃ i, (m : ℝ) < |x i - spliceTail I x y i|}
    change U ∈ residual RealSeq
    apply residual_of_dense_open
    · have heq : U = ⋃ i : ℕ, {y | (m : ℝ) < |x i - spliceTail I x y i|} := by
        ext y
        simp [U]
      rw [heq]
      exact isOpen_iUnion fun i =>
        isOpen_lt continuous_const ((continuous_const.sub
          ((continuous_apply i).comp
            ((continuous_spliceTail I).comp (continuous_const.prodMk continuous_id)))).abs)
    · apply dense_iff_inter_open.mpr
      intro V hVo hVn
      obtain ⟨y, hy⟩ := hVn
      let z : RealSeq := fun i => x i + m + 1
      obtain ⟨J, hJ⟩ := exists_finset_piecewise_mem_of_mem_nhds (hVo.mem_nhds hy) z
      let i := (I ∪ J).sup id + 1
      have hi : i ∉ I ∪ J := fun h => by
        have hle : i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) h
        omega
      have hI : i ∉ I := fun h => hi (Finset.mem_union_left J h)
      have hJ' : i ∉ J := fun h => hi (Finset.mem_union_right I h)
      refine ⟨J.piecewise y z, hJ, i, ?_⟩
      simp only [spliceTail, Finset.piecewise, if_neg hI, if_neg hJ', z]
      have hsub : x i - (x i + (m : ℝ) + 1) = -(m + 1 : ℝ) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
  filter_upwards [eventually_countable_forall.mpr step] with y hy
  intro h
  obtain ⟨M, hM⟩ := h
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge M
  obtain ⟨i, hi⟩ := hy m
  exact (lt_irrefl _) ((hM i).trans_lt (hm.trans_lt hi))

theorem bench_rational_tail_closure (I : Finset ℕ) (x y : RealSeq)
    (hy : ∀ i ∈ I, y i = x i) :
    y ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn I q ∧ z = x + rationalVector q} := by
  classical
  rw [mem_closure_iff]
  intro U hUo hyU
  obtain ⟨J, W, hWo, hWy, hWU⟩ := bench_open_cylinder hUo hyU
  have fields (i : ℕ) : ∃ r : ℚ, x i + (r : ℝ) ∈ W i := by
    let V := (fun a : ℝ => x i + a) ⁻¹' W i
    have hVo : IsOpen V := (hWo i).preimage (continuous_const.add continuous_id)
    have hn : V.Nonempty := ⟨y i - x i, by
      change x i + (y i - x i) ∈ W i
      simpa [add_comm] using hWy i⟩
    obtain ⟨_, hv, ⟨r, rfl⟩⟩ :=
      (show Dense (Set.range (fun q : ℚ => (q : ℝ))) from Rat.denseRange_cast).inter_open_nonempty
        V hVo hn
    exact ⟨r, hv⟩
  choose q hq using fields
  let t := J \ I
  let s : ℕ →₀ ℚ := Finsupp.onFinset t (fun i => if i ∈ t then q i else 0)
    (by intro a h; by_contra! hn; exact h (if_neg hn))
  have hs_apply (i : ℕ) : s i = if i ∈ t then q i else 0 := rfl
  have hsI : VanishesOn I s := by
    intro i hi
    rw [hs_apply, if_neg]
    exact fun ht => (Finset.mem_sdiff.mp ht).2 hi
  refine ⟨x + rationalVector s, hWU ?_, s, hsI, rfl⟩
  intro i hi
  by_cases hI : i ∈ I
  · have hsi := hsI i hI
    simpa [rationalVector, hsi, hy i hI] using hWy i
  · have ht : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hi, hI⟩
    simpa only [Pi.add_apply, rationalVector, hs_apply, if_pos ht] using hq i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchTailPerturb

-- BEGIN COMPLETE MODULE ComparisonProof.BenchBoundedApprox
section
                                       

set_option autoImplicit false

open Set Function Topology

namespace HypersmoothCounterexamples.Comparisons

/-!
Finite prefix distances give a Borel code for the finite-chain closure of
a closed symmetric relation on a compact binary product. Each finite prefix
allows mismatches outside that prefix at the junctions between consecutive
edges. Compactness then recovers a genuine chain under a uniform bound.
-/

private def ChainData {X A : Type*} (R : X → X → Prop) (test : X → A)
    (a b : A) (k : ℕ) (s : ℕ → X × X) : Prop :=
  (∀ i ≤ k, R (s i).1 (s i).2) ∧ test (s 0).1 = a ∧ test (s k).2 = b ∧
    ∀ i < k, test (s i).2 = test (s (i + 1)).1

private def Chain {X A : Type*} (R : X → X → Prop) (test : X → A)
    (a b : A) (k : ℕ) : Prop :=
  ∃ s : ℕ → X × X, ChainData R test a b k s

private theorem chain_single {X A : Type*} {R : X → X → Prop} (test : X → A)
    {x y : X} (h : R x y) : Chain R test (test x) (test y) 0 := by
  refine ⟨fun _ => (x, y), fun _ _ => h, rfl, rfl, ?_⟩
  intro i hi
  omega

private theorem chain_reverse {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hsym : Symmetric R) {a b : A} {k : ℕ} (h : Chain R test a b k) :
    Chain R test b a k := by
  obtain ⟨s, he, ha, hb, hj⟩ := h
  refine ⟨fun i => ((s (k - i)).2, (s (k - i)).1), ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact hsym (he (k - i) (by omega))
  · simpa using hb
  · simpa using ha
  · intro i hi
    have heq : k - (i + 1) + 1 = k - i := by omega
    simpa only [heq] using (hj (k - (i + 1)) (by omega)).symm

private theorem chain_concat {X A : Type*} {R : X → X → Prop} {test : X → A}
    {a b c : A} {k l : ℕ} (hs : Chain R test a b k) (ht : Chain R test b c l) :
    Chain R test a c (k + 1 + l) := by
  obtain ⟨s, hse, hsa, hsb, hsj⟩ := hs
  obtain ⟨t, hte, htb, htc, htj⟩ := ht
  let p := fun i => if i ≤ k then s i else t (i - (k + 1))
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · simpa [p, h] using hse i h
    · simpa [p, h] using hte (i - (k + 1)) (by omega)
  · simpa [p] using hsa
  · have h : ¬ k + 1 + l ≤ k := by omega
    simpa [p, h] using htc
  · intro i hi
    by_cases hilt : i < k
    · simpa [p, le_of_lt hilt, show i + 1 ≤ k by omega] using hsj i hilt
    · by_cases hieq : i = k
      · subst i
        simpa [p, show ¬ k + 1 ≤ k by omega] using hsb.trans htb.symm
      · have h : ¬ i ≤ k := by omega
        have h' : ¬ i + 1 ≤ k := by omega
        have hd : i - (k + 1) + 1 = i + 1 - (k + 1) := by omega
        simpa [p, h, h', hd] using htj (i - (k + 1)) (by omega)

private theorem chain_pad {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hr : ∀ x, R x x) {a b : A} {k l : ℕ} (hkl : k ≤ l) (h : Chain R test a b k) :
    Chain R test a b l := by
  obtain ⟨s, he, ha, hb, hj⟩ := h
  let t := fun i => if i ≤ k then s i else ((s k).2, (s k).2)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · simpa [t, h] using he i h
    · simpa [t, h] using hr (s k).2
  · simpa [t] using ha
  · by_cases hl : l = k
    · simp [t, hl, hb]
    · simp [t, show ¬ l ≤ k by omega, hb]
  · intro i hi
    by_cases hilt : i < k
    · simpa [t, le_of_lt hilt, show i + 1 ≤ k by omega] using hj i hilt
    · by_cases hieq : i = k
      · subst i
        simp [t, show ¬ k + 1 ≤ k by omega]
      · simp [t, show ¬ i ≤ k by omega, show ¬ i + 1 ≤ k by omega]

private theorem closed_chainData {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [T2Space A] {R : X → X → Prop} (hR : IsClosed {p : X × X | R p.1 p.2})
    {test : X → A} (hTest : Continuous test) (a b : A) (k : ℕ) :
    IsClosed {s : ℕ → X × X | ChainData R test a b k s} := by
  have he : IsClosed {s : ℕ → X × X | ∀ i ≤ k, R (s i).1 (s i).2} := by
    have heq : {s : ℕ → X × X | ∀ i ≤ k, R (s i).1 (s i).2} =
        ⋂ i : ℕ, ⋂ _ : i ≤ k, (fun s : ℕ → X × X => s i) ⁻¹' {p | R p.1 p.2} := by
      ext s
      simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hR.preimage (continuous_apply i)
  have hj : IsClosed {s : ℕ → X × X | ∀ i < k, test (s i).2 = test (s (i + 1)).1} := by
    have heq : {s : ℕ → X × X | ∀ i < k, test (s i).2 = test (s (i + 1)).1} =
        ⋂ i : ℕ, ⋂ _ : i < k, {s : ℕ → X × X | test (s i).2 = test (s (i + 1)).1} := by
      ext s
      simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
      (hTest.comp (continuous_snd.comp (continuous_apply i)))
      (hTest.comp (continuous_fst.comp (continuous_apply (i + 1))))
  exact he.inter ((isClosed_eq (hTest.comp (continuous_fst.comp (continuous_apply 0)))
    continuous_const).inter ((isClosed_eq (hTest.comp (continuous_snd.comp (continuous_apply k)))
      continuous_const).inter hj))

private theorem capDist_exists {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : ∃ j, j = n + 1 ∨ Chain R test a b j :=
  ⟨n + 1, Or.inl rfl⟩

private noncomputable def capDist {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : ℕ := by
  classical
  exact Nat.find (capDist_exists R test n a b)

private theorem capDist_le {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) : capDist R test n a b ≤ n + 1 := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

private theorem capDist_spec {X A : Type*} (R : X → X → Prop) (test : X → A)
    (n : ℕ) (a b : A) :
    capDist R test n a b = n + 1 ∨ Chain R test a b (capDist R test n a b) := by
  classical
  exact Nat.find_spec (capDist_exists R test n a b)

private theorem capDist_self {X A : Type*} {R : X → X → Prop} (hr : ∀ x, R x x)
    (test : X → A) (n : ℕ) (x : X) : capDist R test n (test x) (test x) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr (chain_single test (hr x))))

private theorem capDist_diff {X A : Type*} {R : X → X → Prop} {test : X → A}
    (hsym : Symmetric R) {a b : A} {k : ℕ} (h : Chain R test a b k) (n : ℕ) (c : A) :
    |(capDist R test n a c : ℝ) - capDist R test n b c| ≤ (k : ℝ) + 1 := by
  classical
  have bound {u v : A} (hh : Chain R test u v k) :
      capDist R test n u c ≤ capDist R test n v c + k + 1 := by
    obtain heq | hh' := capDist_spec R test n v c
    · have hle := capDist_le R test n u c
      omega
    · have H := chain_concat hh hh'
      have hc : capDist R test n u c ≤ k + 1 + capDist R test n v c :=
        Nat.find_min' _ (Or.inr H)
      omega
  have h₁ : (capDist R test n a c : ℝ) ≤
      (capDist R test n b c : ℝ) + (k : ℝ) + 1 := by exact_mod_cast bound h
  have h₂ : (capDist R test n b c : ℝ) ≤
      (capDist R test n a c : ℝ) + (k : ℝ) + 1 := by exact_mod_cast bound (chain_reverse hsym h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bench_compact_chain_borelReducible_boundedDifference
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : X → X → Prop) (hr : ∀ x, R x x) (hs : Symmetric R)
    (hClosed : IsClosed {p : X × X | R p.1 p.2})
    (test : ∀ n, X → Fin n → Bool) (hTest : ∀ n, Continuous (test n))
    (hMono : ∀ m n, m ≤ n → ∀ x y, test n x = test n y → test m x = test m y)
    (hSep : ∀ x y, (∀ n, test n x = test n y) → x = y) :
    BorelReducible (Relation.ReflTransGen R) BoundedDifference := by
  classical
  let Words := Σ n : ℕ, Fin n → Bool
  letI : Nonempty Words := ⟨⟨0, fun _ => false⟩⟩
  obtain ⟨enumeration, hEnumeration⟩ := exists_surjective_nat Words
  let coord (w : Words) (x : X) : ℝ :=
    capDist R (test w.1) w.1 (test w.1 x) w.2
  let code (x : X) (i : ℕ) : ℝ := coord (enumeration i) x
  refine ⟨code, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro i
    exact (measurable_of_countable (fun a : Fin (enumeration i).1 → Bool =>
      (capDist R (test (enumeration i).1) (enumeration i).1 a (enumeration i).2 : ℝ))).comp
      (hTest _).measurable
  · intro x y
    constructor
    · intro hxy
      have hChains : ∃ k, ∀ n, Chain R (test n) (test n x) (test n y) k := by
        induction hxy with
        | refl => exact ⟨0, fun n => chain_single (test n) (hr x)⟩
        | @tail y z hxy hyz ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨k + 1 + 0, fun n => chain_concat (hk n) (chain_single (test n) hyz)⟩
      obtain ⟨k, hk⟩ := hChains
      exact ⟨(k : ℝ) + 1, fun i =>
        capDist_diff hs (hk (enumeration i).1) (enumeration i).1 (enumeration i).2⟩
    · rintro ⟨M, hM⟩
      obtain ⟨L : ℕ, hL⟩ := exists_nat_ge M
      have hChains (n : ℕ) : Chain R (test n) (test n x) (test n y) L := by
        let m := max n L
        obtain ⟨i, hi⟩ := hEnumeration (⟨m, test m y⟩ : Words)
        have hb := (hM i).trans hL
        change |coord (enumeration i) x - coord (enumeration i) y| ≤ (L : ℝ) at hb
        rw [hi] at hb
        change |(capDist R (test m) m (test m x) (test m y) : ℝ) -
          (capDist R (test m) m (test m y) (test m y) : ℝ)| ≤ (L : ℝ) at hb
        rw [capDist_self hr, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hb
        have hCap : capDist R (test m) m (test m x) (test m y) ≤ L := by exact_mod_cast hb
        have hPath := (capDist_spec R (test m) m (test m x) (test m y)).resolve_left
          (by intro h; rw [h] at hCap; dsimp [m] at hCap; omega)
        obtain ⟨s, he, h0, h1, hj⟩ := chain_pad hr hCap hPath
        exact ⟨s, he, hMono n m (le_max_left _ _) _ _ h0,
          hMono n m (le_max_left _ _) _ _ h1,
          fun k hk => hMono n m (le_max_left _ _) _ _ (hj k hk)⟩
      let F (n : ℕ) := {s : ℕ → X × X | ChainData R (test n) (test n x) (test n y) L s}
      have hF : ∀ n, IsClosed (F n) :=
        fun n => closed_chainData hClosed (hTest n) (test n x) (test n y) L
      have hFmono : Antitone F := by
        intro m n hmn s hs'
        obtain ⟨he, h0, h1, hj⟩ := hs'
        exact ⟨he, hMono m n hmn _ _ h0, hMono m n hmn _ _ h1,
          fun k hk => hMono m n hmn _ _ (hj k hk)⟩
      obtain ⟨s, hS⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F (fun n => hFmono (Nat.le_succ n)) (fun n => hChains n) ((hF 0).isCompact) hF
      have H (n : ℕ) : ChainData R (test n) (test n x) (test n y) L s :=
        mem_iInter.mp hS n
      have h0 : (s 0).1 = x := hSep _ _ fun n => (H n).2.1
      have h1 : (s L).2 = y := hSep _ _ fun n => (H n).2.2.1
      have hj (i : ℕ) (hi : i < L) : (s i).2 = (s (i + 1)).1 :=
        hSep _ _ fun n => (H n).2.2.2 i hi
      have hReach (i : ℕ) (hi : i ≤ L) : Relation.ReflTransGen R x (s i).2 := by
        induction i with
        | zero =>
          rw [← h0]
          exact Relation.ReflTransGen.single ((H 0).1 0 hi)
        | succ i ih =>
          apply Relation.ReflTransGen.tail _ ((H 0).1 (i + 1) hi)
          rw [← hj i (by omega)]
          exact ih (by omega)
      rw [← h1]
      exact hReach L le_rfl

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchBoundedApprox

-- BEGIN COMPLETE MODULE ComparisonProof.BenchBoundedShift
section
                                         
                           

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private def shortCrop {d : ℕ} (v : Fin d → Fin 2) : Quadrant d := fun i => (v i).val

private def CropEdge (d : ℕ) (x y : Quadrant d → Cantor) : Prop :=
  ∃ a b : Fin d → Fin 2, forward (shortCrop a) x = forward (shortCrop b) y

private theorem cropEdge_reflexive (d : ℕ) : ∀ x, CropEdge d x x :=
  fun _ => ⟨0, 0, rfl⟩

private theorem cropEdge_symmetric (d : ℕ) : Symmetric (CropEdge d) := by
  rintro x y ⟨a, b, h⟩
  exact ⟨b, a, h.symm⟩

private theorem isClosed_cropEdge (d : ℕ) :
    IsClosed {p : (Quadrant d → Cantor) × (Quadrant d → Cantor) | CropEdge d p.1 p.2} := by
  have heq : {p : (Quadrant d → Cantor) × (Quadrant d → Cantor) | CropEdge d p.1 p.2} =
      ⋃ a : Fin d → Fin 2, ⋃ b : Fin d → Fin 2,
        {p | forward (shortCrop a) p.1 = forward (shortCrop b) p.2} := by
    ext p
    simp [CropEdge]
  rw [heq]
  exact isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b =>
    isClosed_eq ((forward_continuous (shortCrop a)).comp continuous_fst)
      ((forward_continuous (shortCrop b)).comp continuous_snd)

private theorem cropEdge_forward {d : ℕ} (a : Fin d → Fin 2) (x : Quadrant d → Cantor) :
    CropEdge d x (forward (shortCrop a) x) := by
  refine ⟨a, 0, ?_⟩
  have h0 : shortCrop (0 : Fin d → Fin 2) = 0 := rfl
  funext i
  simp [h0, forward]

private theorem cropChain_forward {d : ℕ} (a : Quadrant d) (x : Quadrant d → Cantor) :
    Relation.ReflTransGen (CropEdge d) x (forward a x) := by
  classical
  have h (n : ℕ) :
      ∀ (a : Quadrant d) (x : Quadrant d → Cantor), (∀ i, a i ≤ n) →
        Relation.ReflTransGen (CropEdge d) x (forward a x) := by
    induction n with
    | zero =>
      intro a x ha
      have ha0 : a = 0 := funext fun i => Nat.eq_zero_of_le_zero (ha i)
      subst a
      have hx : forward (0 : Quadrant d) x = x := by funext i; simp [forward]
      rw [hx]
    | succ n ih =>
      intro a x ha
      let first : Fin d → Fin 2 := fun i => if a i = 0 then 0 else 1
      let rest : Quadrant d := fun i => a i - shortCrop first i
      have hb (i : Fin d) : rest i ≤ n := by
        have hi := ha i
        by_cases hz : a i = 0
        · simp [rest, shortCrop, first, hz]
        · simp only [rest, shortCrop, first, if_neg hz, Fin.val_one]
          omega
      have haEq : rest + shortCrop first = a := by
        funext i
        change (a i - shortCrop first i) + shortCrop first i = a i
        apply Nat.sub_add_cancel
        by_cases h : a i = 0
        · simp [shortCrop, first, h]
        · simp [shortCrop, first, h, Nat.one_le_iff_ne_zero]
      have hf := (Relation.ReflTransGen.single (cropEdge_forward first x)).trans
        (ih rest (forward (shortCrop first) x) hb)
      rwa [forward_add_eq, haEq] at hf
  exact h (Finset.univ.sup a) a x (fun i => Finset.le_sup (f := a) (Finset.mem_univ i))

private theorem cropChain_iff_shiftRel {d : ℕ} (x y : Quadrant d → Cantor) :
    Relation.ReflTransGen (CropEdge d) x y ↔ ShiftRel d Cantor x y := by
  constructor
  · intro h
    induction h with
    | refl => exact commonFuture_refl x
    | @tail y z hxy hyz ih =>
      obtain ⟨a, b, h⟩ := hyz
      exact commonFuture_trans ih ⟨shortCrop a, shortCrop b, h⟩
  · rintro ⟨a, b, h⟩
    exact (cropChain_forward a x).trans ((Relation.ReflTransGen.symmetric
      (cropEdge_symmetric d)) (h ▸ cropChain_forward b y : _))

private noncomputable def arrayBits (d : ℕ) : ℕ ≃ (Quadrant d × ℕ) := by
  letI : Infinite (Quadrant d × ℕ) :=
    Infinite.of_injective (fun n : ℕ => ((0 : Quadrant d), n))
      (fun _ _ h => congrArg Prod.snd h)
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ (Quadrant d × ℕ)))

private noncomputable def initialArrayBits (d n : ℕ) (x : Quadrant d → Cantor) :
    Fin n → Bool :=
  fun i => x (arrayBits d i.val).1 (arrayBits d i.val).2

theorem bench_shift_borelReducible_boundedDifference (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) BoundedDifference := by
  obtain ⟨f, hf, hred⟩ := bench_compact_chain_borelReducible_boundedDifference
    (CropEdge d) (cropEdge_reflexive d) (cropEdge_symmetric d) (isClosed_cropEdge d)
    (initialArrayBits d)
    (fun n => continuous_pi fun i => (continuous_apply (arrayBits d i.val).2).comp
      (continuous_apply (arrayBits d i.val).1))
    (fun m n h x y hxy => funext fun i => congrFun hxy (Fin.castLE h i))
    (fun x y hxy => funext fun u => funext fun j => by
      obtain ⟨i, hi⟩ := (arrayBits d).surjective (u, j)
      simpa [initialArrayBits, hi] using congrFun (hxy (i + 1)) (⟨i, by omega⟩ : Fin (i + 1)))
  exact ⟨f, hf, fun x y => (cropChain_iff_shiftRel x y).symm.trans (hred x y)⟩

theorem bench_action_borelReducible_boundedDifference {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) BoundedDifference :=
  (bench_actionRel_cantor hT).trans (bench_shift_borelReducible_boundedDifference d)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchBoundedShift

-- BEGIN COMPLETE MODULE ComparisonProof.BenchJumpLower
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Each real carries both the row's tag and the current bit. -/
private def taggedRow (i : ℕ) (x : Cantor) (n : ℕ) : Cantor
  | 0 => x n
  | j + 1 => decide (i = j)

private theorem measurable_taggedRow (i : ℕ) : Measurable (taggedRow i) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_pi_apply n
  | succ j => exact measurable_const

private theorem taggedRow_eventual_iff (i j : ℕ) (x y : Cantor) :
    E1 (taggedRow i x) (taggedRow j y) ↔ i = j ∧ E0 x y := by
  constructor
  · rintro ⟨n, h⟩
    have hTag := congrFun (h n le_rfl) (i + 1)
    have hij : i = j := by
      change decide (i = i) = decide (j = i) at hTag
      simpa [eq_comm] using hTag
    exact ⟨hij, ⟨n, fun k hk => congrFun (h k hk) 0⟩⟩
  · rintro ⟨rfl, n, h⟩
    refine ⟨n, fun k hk => funext ?_⟩
    intro b
    cases b with
    | zero => exact h k hk
    | succ b => rfl

theorem bench_E3_borelReducible_friedmanStanleyJump :
    BorelReducible E3 (FriedmanStanleyJump E1) := by
  refine ⟨fun (x : ℕ → Cantor) i => taggedRow i (x i), ?_, ?_⟩
  · exact measurable_pi_lambda _ (fun i => (measurable_taggedRow i).comp (measurable_pi_apply i))
  · intro x y
    constructor
    · intro h
      exact ⟨fun i => ⟨i, (taggedRow_eventual_iff i i _ _).mpr ⟨rfl, h i⟩⟩,
        fun i => ⟨i, (taggedRow_eventual_iff i i _ _).mpr ⟨rfl, h i⟩⟩⟩
    · intro h i
      obtain ⟨j, hj⟩ := h.1 i
      obtain ⟨rfl, hxy⟩ := (taggedRow_eventual_iff i j _ _).mp hj
      exact hxy

theorem bench_E3_borelReducible_bernoulliJump (G : Type*) [AddMonoid G]
    [Countable G] [Infinite G] :
    BorelReducible E3 (BernoulliJump (G := G) E1) := by
  classical
  let e : G ≃ ℕ := Classical.choice (inferInstance : Nonempty (G ≃ ℕ))
  refine ⟨fun (x : ℕ → Cantor) g => taggedRow (e g) (x (e g)), ?_, ?_⟩
  · exact measurable_pi_lambda _ (fun g =>
      (measurable_taggedRow (e g)).comp (measurable_pi_apply (e g)))
  · intro x y
    constructor
    · intro h
      refine ⟨0, fun g => ?_⟩
      rw [add_zero]
      exact (taggedRow_eventual_iff (e g) (e g) _ _).mpr ⟨rfl, h (e g)⟩
    · rintro ⟨c, h⟩
      have hc : c = 0 := by
        have htag := (taggedRow_eventual_iff (e (0 + c)) (e 0) _ _).mp (h 0)
        exact (zero_add c).symm.trans (e.injective htag.1)
      intro i
      subst c
      obtain ⟨g, rfl⟩ := e.surjective i
      have hg := h g
      rw [add_zero] at hg
      exact ((taggedRow_eventual_iff (e g) (e g) _ _).mp hg).2

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchJumpLower

-- BEGIN COMPLETE MODULE ComparisonProof.BenchJumpQuotient
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Only shifts lying in the image of the given subaction are used. -/
def SubactionFuture {d : ℕ} {M X : Type*} [AddMonoid M] [AddAction (Quadrant d) X]
    (e : M →+ Quadrant d) (x y : X) : Prop :=
  ∃ u v : M, e u +ᵥ x = e v +ᵥ y

/-- Code the subaction classes of named translates using a section of the
quotient. Cofinal kernel shifts allow the two witnesses to be padded. -/
theorem bench_quotient_jump_bounds {d : ℕ} {M G X : Type*}
    [AddMonoid M] [AddCommGroup G] [Countable G]
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (e : M →+ Quadrant d) (proj : Quadrant d →+ G) (sectionMap : G → Quadrant d)
    (hSection : Function.RightInverse sectionMap proj)
    (hAlign : ∀ a b : Quadrant d, proj a = proj b →
      ∃ u v : M, a + e u = b + e v)
    (hDeep : ∀ a : Quadrant d, ∃ u : M, a ≤ e u)
    (hSmall : BorelReducible (SubactionFuture (X := X) e) E1) :
    BorelReducible (ActionRel (d := d) (X := X)) (BernoulliJump (G := G) E1) ∧
      BorelReducible (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  obtain ⟨name, hName, hClass⟩ := hSmall
  let q (x : X) (g : G) := name (sectionMap g +ᵥ x)
  have hMeas (g : G) : Measurable (fun x => q x g) := hName.comp (hT (sectionMap g))
  have align {x y : X} {a b : Quadrant d} (hab : a +ᵥ x = b +ᵥ y) (g : G) :
      E1 (q x (g + (proj a - proj b))) (q y g) := by
    let A := sectionMap (g + (proj a - proj b))
    let B := sectionMap g
    have hAB : proj (A + b) = proj (B + a) := by
      rw [map_add, map_add]
      change proj (sectionMap (g + (proj a - proj b))) + proj b =
        proj (sectionMap g) + proj a
      rw [hSection, hSection]
      abel
    obtain ⟨m, n, hmn⟩ := hAlign (A + b) (B + a) hAB
    obtain ⟨v, hv⟩ := hDeep (fun i => max (a i) (b i))
    have hAv : a ≤ A + e m + e v := fun i =>
      ((le_max_left _ _).trans (hv i)).trans (by simp)
    have hBv : b ≤ B + e n + e v := fun i =>
      ((le_max_right _ _).trans (hv i)).trans (by simp)
    let c : Quadrant d := A + e m + e v - a
    have haEq : A + e m + e v = c + a := by
      ext i
      change (A i + e m i) + e v i = (A i + e m i + e v i - a i) + a i
      exact (Nat.sub_add_cancel (hAv i)).symm
    have hbEq : B + e n + e v = c + b := by
      ext i
      have hw := congrFun hmn i
      have ha := congrFun haEq i
      simp only [Pi.add_apply] at hw ha ⊢
      omega
    apply (hClass _ _).mp
    refine ⟨m + v, n + v, ?_⟩
    change e (m + v) +ᵥ (A +ᵥ x) = e (n + v) +ᵥ (B +ᵥ y)
    rw [← add_vadd, ← add_vadd, map_add, map_add]
    have hL : e m + e v + A = c + a := by
      rw [← haEq]
      ac_rfl
    have hR : e n + e v + B = c + b := by
      rw [← hbEq]
      ac_rfl
    rw [hL, hR, add_vadd, add_vadd, hab]
  have reflect (x y : X) (g h : G) (he : E1 (q x g) (q y h)) :
      ActionRel (d := d) x y := by
    obtain ⟨a, b, hab⟩ := (hClass _ _).mpr he
    exact ⟨e a + sectionMap g, e b + sectionMap h, by
      simpa only [add_vadd] using hab⟩
  constructor
  · refine ⟨q, measurable_pi_lambda _ hMeas, fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨proj a - proj b, align hab⟩
    · rintro ⟨c, h⟩
      exact reflect x y (0 + c) 0 (h 0)
  · obtain ⟨enumeration, hEnumeration⟩ := exists_surjective_nat G
    refine ⟨fun x i => q x (enumeration i),
      measurable_pi_lambda _ (fun i => hMeas (enumeration i)), fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      let c := proj a - proj b
      constructor
      · intro i
        obtain ⟨j, hj⟩ := hEnumeration (enumeration i - c)
        exact ⟨j, by simpa [hj, c] using align hab (enumeration i - c)⟩
      · intro j
        obtain ⟨i, hi⟩ := hEnumeration (enumeration j + c)
        exact ⟨i, by simpa [hi, c] using align hab (enumeration j)⟩
    · intro h
      obtain ⟨j, hj⟩ := h.1 0
      exact reflect x y (enumeration 0) (enumeration j) hj

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchJumpQuotient

-- BEGIN COMPLETE MODULE ComparisonProof.BenchOneMap
section
                                       

set_option autoImplicit false

open Function Set

namespace HypersmoothCounterexamples.Comparisons

/-- Two points in the relation of a single selfmap have a common iterate. -/
def IteratedFuture {X : Type*} (f : X → X) (x y : X) : Prop :=
  ∃ a b : ℕ, f^[a] x = f^[b] y

private theorem iteratedFuture_equivalence {X : Type*} (f : X → X) :
    Equivalence (IteratedFuture f) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h, ← iterate_add_apply, add_comm c b,
      iterate_add_apply, h', ← iterate_add_apply]

private def Often {X : Type*} (f : X → X) (P : X → X → Prop) (x : X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P x (f^[k] x)

private theorem measurableSet_often {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {P : X → X → Prop}
    (hP : MeasurableSet {p : X × X | P p.1 p.2}) :
    MeasurableSet {x | Often f P x} := by
  have heq : {x | Often f P x} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, (fun x => (x, f^[k] x)) ⁻¹' {p | P p.1 p.2} := by
    ext x
    simp [Often]
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => hP.preimage (measurable_id.prodMk (hf.iterate k))

private theorem often_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (h : Often f (fun _ => P) x) : Often f (fun _ => Q) y := by
  obtain ⟨a, b, hab⟩ := hxy
  intro n
  obtain ⟨k, hk, hPk⟩ := h (n + a)
  have ha : a ≤ k := by omega
  refine ⟨(k - a) + b, by omega, (hPQ _).mp ?_⟩
  rw [iterate_add_apply, ← hab, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact hPk

private def initialBits {X : Type*} (c : X → Cantor) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i => c x i.val

private theorem measurable_prefix {X : Type*} [MeasurableSpace X] {c : X → Cantor}
    (hc : Measurable c) (n : ℕ) : Measurable (initialBits c n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hc

/-- At each depth, take the lexicographically first prefix appearing
arbitrarily late along the orbit. -/
private noncomputable def clusterPrefix {X : Type*} (f : X → X) (c : X → Cantor) :
    (n : ℕ) → X → Fin n → Bool
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
    have := Classical.propDecidable (Often f (fun x z =>
      initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x)
    Fin.snoc (clusterPrefix f c n x)
      (if Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x
        then false else true)

private theorem prefix_succ {X : Type*} (c : X → Cantor) (n : ℕ) (z : X) :
    initialBits c (n + 1) z = Fin.snoc (initialBits c n z) (c z n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [initialBits]
  · simp [initialBits]

private theorem clusterPrefix_often {X : Type*} (f : X → X) (c : X → Cantor)
    (n : ℕ) (x : X) : Often f (fun x z => initialBits c n z = clusterPrefix f c n x) x := by
  classical
  induction n with
  | zero =>
    exact fun k => ⟨k, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    by_cases hP : Often f P x
    · intro k
      obtain ⟨m, hkm, hp, hbit⟩ := hP k
      refine ⟨m, hkm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hp, hbit, clusterPrefix, if_pos ht]
    · have hNo : ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
          ¬ (initialBits c n (f^[k] x) = clusterPrefix f c n x ∧ c (f^[k] x) n = false) := by
        simpa only [Often, P, not_forall, not_exists, not_and] using hP
      obtain ⟨b, hb⟩ := hNo
      intro k
      obtain ⟨m, hm, hpm⟩ := ih (max k b)
      have hbit : c (f^[m] x) n = true := by
        cases ht : c (f^[m] x) n with
        | true => rfl
        | false => exact (hb m ((le_max_right k b).trans hm) ⟨hpm, ht⟩).elim
      refine ⟨m, (le_max_left k b).trans hm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : ¬ Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hpm, hbit, clusterPrefix, if_neg ht]

private theorem clusterPrefix_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) (n : ℕ) :
    clusterPrefix f c n x = clusterPrefix f c n y := by
  classical
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let P : X → Prop := fun z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    let Q : X → Prop := fun z => initialBits c n z = clusterPrefix f c n y ∧ c z n = false
    have heq : Often f (fun _ => P) x ↔ Often f (fun _ => Q) y :=
      ⟨often_transfer hxy (fun z => by simp [P, Q, ih]),
        often_transfer ((iteratedFuture_equivalence f).symm hxy)
          (fun z => by simp [P, Q, ih])⟩
    have hbit : (if Often f (fun _ => P) x then false else true) =
        (if Often f (fun _ => Q) y then false else true) := by rw [heq]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [clusterPrefix, Fin.snoc_last] using hbit
    · simpa only [clusterPrefix, Fin.snoc_castSucc] using congrFun ih j

private theorem measurable_clusterPrefix {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    Measurable (clusterPrefix f c n) := by
  classical
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    have hP : MeasurableSet {p : X × X | P p.1 p.2} :=
      (measurableSet_eq_fun ((measurable_prefix hc n).comp measurable_snd)
        (ih.comp measurable_fst)).inter
        (((measurable_pi_apply n).comp (hc.comp measurable_snd)) (measurableSet_singleton false))
    have hbit : Measurable (fun x => if Often f P x then false else true) :=
      Measurable.ite (measurableSet_often hf hP) measurable_const measurable_const
    apply measurable_pi_lambda
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [clusterPrefix, P] using hbit
    · simpa [clusterPrefix] using (measurable_pi_apply i).comp ih

private noncomputable def clusterName {X : Type*} (f : X → X) (c : X → Cantor) (x : X) :
    Cantor := fun n => clusterPrefix f c (n + 1) x (Fin.last n)

private theorem clusterPrefix_name {X : Type*} (f : X → X) (c : X → Cantor)
    (x : X) (n : ℕ) (i : Fin n) : clusterPrefix f c n x i = clusterName f c x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases rfl (fun j => ?_) i
    simpa only [clusterPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem clusterName_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) :
    clusterName f c x = clusterName f c y :=
  funext fun n => congrFun (clusterPrefix_invariant c hxy (n + 1)) _

private theorem measurable_clusterName {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) :
    Measurable (clusterName f c) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (Fin.last n)).comp
    (measurable_clusterPrefix hf hc (n + 1))

private def PeriodicOrbit {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

private theorem periodicOrbit_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) (hp : PeriodicOrbit f x) : PeriodicOrbit f y := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨r, s, hrs, hT⟩ := hp
  have hpad : f^[r + a] x = f^[s + a] x := by
    rw [add_comm r a, add_comm s a, iterate_add_apply, iterate_add_apply, hT]
  refine ⟨r + b, s + b, by omega, ?_⟩
  rwa [iterate_add_apply, iterate_add_apply, ← hab, ← iterate_add_apply, ← iterate_add_apply]

private theorem measurableSet_periodicOrbit {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {f : X → X} (hf : Measurable f) : MeasurableSet {x | PeriodicOrbit f x} := by
  have heq : {x | PeriodicOrbit f x} =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ _ : a < b, {x | f^[a] x = f^[b] x} := by
    ext x
    simp [PeriodicOrbit]
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => measurableSet_eq_fun (hf.iterate a) (hf.iterate b)

private theorem periodicOrbit_boundedRepresentation {X : Type*} {f : X → X} {x : X}
    {a b : ℕ} (hab : a < b) (hp : f^[a] x = f^[b] x) :
    ∀ t : ℕ, ∃ j < b, f^[t] x = f^[j] x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < b
    · exact ⟨t, ht, rfl⟩
    · let t' := (t - b) + a
      have hlt : t' < t := by dsimp [t']; omega
      have htt : f^[t] x = f^[t'] x := by
        calc
          f^[t] x = f^[(t - b) + b] x := by rw [Nat.sub_add_cancel (by omega)]
          _ = f^[(t - b) + a] x := by rw [iterate_add_apply, iterate_add_apply, hp]
      obtain ⟨j, hj, heq⟩ := ih t' hlt
      exact ⟨j, hj, htt.trans heq⟩

private theorem periodicOrbit_name_realized {X : Type*} {f : X → X} (c : X → Cantor)
    {x : X} (hp : PeriodicOrbit f x) : ∃ t, c (f^[t] x) = clusterName f c x := by
  classical
  obtain ⟨a, b, hab, hperiod⟩ := hp
  by_contra! hn
  have hdiff : ∀ j : Fin b, ∃ i : ℕ, c (f^[j.val] x) i ≠ clusterName f c x i := by
    intro j
    by_contra! h
    exact hn j.val (funext h)
  choose d hd using hdiff
  let N := (Finset.univ.sup d) + 1
  obtain ⟨t, _, hprefix⟩ := clusterPrefix_often f c N x 0
  obtain ⟨j, hj, hrep⟩ := periodicOrbit_boundedRepresentation hab hperiod t
  let jj : Fin b := ⟨j, hj⟩
  have hDj : d jj < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ jj))
  have heq := congrFun hprefix (⟨d jj, hDj⟩ : Fin N)
  rw [clusterPrefix_name] at heq
  change c (f^[t] x) (d jj) = clusterName f c x (d jj) at heq
  rw [hrep] at heq
  exact hd jj heq

private def Marker {X : Type*} (f : X → X) (c : X → Cantor) (n : ℕ) (z : X) : Prop :=
  initialBits c n z = clusterPrefix f c n z ∧ c z ≠ clusterName f c z

private theorem measurableSet_marker {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    MeasurableSet {z | Marker f c n z} :=
  (measurableSet_eq_fun (measurable_prefix hc n) (measurable_clusterPrefix hf hc n)).inter
    (measurableSet_eq_fun hc (measurable_clusterName hf hc)).compl

private theorem marker_eventually_avoided {X : Type*} (f : X → X) (c : X → Cantor)
    (z : X) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ Marker f c n z := by
  classical
  by_cases h : c z = clusterName f c z
  · exact ⟨0, fun _ _ hM => hM.2 h⟩
  · have hdiff : ∃ i : ℕ, c z i ≠ clusterName f c z i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨i + 1, fun n hn hM => hi ?_⟩
    have hb := congrFun hM.1 (⟨i, by omega⟩ : Fin n)
    rwa [clusterPrefix_name] at hb

private theorem aperiodic_marker_hit {X : Type*} {f : X → X} {c : X → Cantor}
    (hc : Injective c) (n : ℕ) {x : X} (hx : ¬ PeriodicOrbit f x) :
    ∃ t, Marker f c n (f^[t] x) := by
  classical
  have rel (t : ℕ) : IteratedFuture f x (f^[t] x) := ⟨t, 0, rfl⟩
  have pref (t : ℕ) : clusterPrefix f c n (f^[t] x) = clusterPrefix f c n x :=
    (clusterPrefix_invariant c (rel t) n).symm
  have name (t : ℕ) : clusterName f c (f^[t] x) = clusterName f c x :=
    (clusterName_invariant c (rel t)).symm
  obtain ⟨t, _, ht⟩ := clusterPrefix_often f c n x 0
  by_cases h : c (f^[t] x) = clusterName f c x
  · obtain ⟨u, hu, hup⟩ := clusterPrefix_often f c n x (t + 1)
    refine ⟨u, pref u ▸ hup, ?_⟩
    rw [name u]
    intro heq
    exact hx ⟨t, u, by omega, hc (h.trans heq.symm)⟩
  · refine ⟨t, pref t ▸ ht, ?_⟩
    rwa [name t]

private theorem measurable_iterate_variable {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {n : X → ℕ} (hn : Measurable n) :
    Measurable (fun x => f^[n x] x) := by
  intro S hS
  have hEq : (fun x => f^[n x] x) ⁻¹' S =
      ⋃ k : ℕ, (n ⁻¹' {k}) ∩ (f^[k] ⁻¹' S) := by
    ext x
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun k =>
    (hn (measurableSet_singleton k)).inter ((hf.iterate k) hS)

private def tagged (b : Bool) (s : Cantor) : Cantor
  | 0 => b
  | n + 1 => s n

private theorem measurable_tagged (b : Bool) : Measurable (tagged b) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_pi_apply j

/-- The first hits of recurrent prefix markers give an eventual-equality code. -/
theorem bench_iteratedFuture_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f) :
    BorelReducible (IteratedFuture f) E1 := by
  classical
  obtain ⟨c, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let P (n : ℕ) (x : X) (t : ℕ) : Prop := Marker f c n (f^[t] x) ∨ PeriodicOrbit f x
  have hit (n : ℕ) (x : X) : ∃ t, P n x t := by
    by_cases hx : PeriodicOrbit f x
    · exact ⟨0, Or.inr hx⟩
    · obtain ⟨t, ht⟩ := aperiodic_marker_hit hinj n hx
      exact ⟨t, Or.inl ht⟩
  let k (n : ℕ) (x : X) : ℕ := Nat.find (hit n x)
  have hm (n t : ℕ) : MeasurableSet {x | P n x t} :=
    ((measurableSet_marker hf hc n).preimage (hf.iterate t)).union
      (measurableSet_periodicOrbit hf)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (hit n) (hm n)
  let q (x : X) (n : ℕ) :=
    if PeriodicOrbit f x then tagged true (clusterName f c x)
    else tagged false (c (f^[k n x] x))
  refine ⟨q, measurable_pi_lambda _ (fun n => ?_), fun x y => ?_⟩
  · exact Measurable.ite (measurableSet_periodicOrbit hf)
      ((measurable_tagged true).comp (measurable_clusterName hf hc))
      ((measurable_tagged false).comp (hc.comp (measurable_iterate_variable hf (hk n))))
  · constructor
    · intro hxy
      by_cases hx : PeriodicOrbit f x
      · have hy := periodicOrbit_transfer hxy hx
        exact ⟨0, fun n _ => by simp [q, hx, hy, clusterName_invariant c hxy]⟩
      · have hy : ¬ PeriodicOrbit f y := fun h =>
          hx (periodicOrbit_transfer ((iteratedFuture_equivalence f).symm hxy) h)
        obtain ⟨a, b, hab⟩ := hxy
        have finiteAvoid (z : X) (l : ℕ) :
            ∃ N : ℕ, ∀ t < l, ∀ n ≥ N, ¬ Marker f c n (f^[t] z) := by
          have H (i : Fin l) := marker_eventually_avoided f c (f^[i.val] z)
          choose m hm using H
          refine ⟨Finset.univ.sup m, fun t ht n hn => ?_⟩
          let i : Fin l := ⟨t, ht⟩
          have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
          exact hm i n (hle.trans hn)
        obtain ⟨L, hL⟩ := finiteAvoid x a
        obtain ⟨M, hM⟩ := finiteAvoid y b
        refine ⟨max L M, fun n hn => ?_⟩
        have hitx : Marker f c n (f^[k n x] x) := (Nat.find_spec (hit n x)).resolve_right hx
        have hity : Marker f c n (f^[k n y] y) := (Nat.find_spec (hit n y)).resolve_right hy
        have hax : a ≤ k n x := le_of_not_gt (fun h => hL _ h n ((le_max_left L M).trans hn) hitx)
        have hby : b ≤ k n y := le_of_not_gt (fun h => hM _ h n ((le_max_right L M).trans hn) hity)
        have heq (r : ℕ) : f^[r + a] x = f^[r + b] y := by
          rw [iterate_add_apply, iterate_add_apply, hab]
        have hxy' : k n y ≤ k n x - a + b := Nat.find_min' (hit n y) (Or.inl (by
          rw [← heq, Nat.sub_add_cancel hax]
          exact hitx))
        have hyx' : k n x ≤ k n y - b + a := Nat.find_min' (hit n x) (Or.inl (by
          rw [heq, Nat.sub_add_cancel hby]
          exact hity))
        have hkEq : k n x - a + b = k n y := by omega
        have hstates : f^[k n x] x = f^[k n y] y := by
          simpa only [Nat.sub_add_cancel hax, hkEq] using heq (k n x - a)
        simp [q, hx, hy, hstates]
    · rintro ⟨n, hn⟩
      have heq := hn n le_rfl
      by_cases hx : PeriodicOrbit f x <;> by_cases hy : PeriodicOrbit f y
      · have heqn : clusterName f c x = clusterName f c y := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        obtain ⟨a, ha⟩ := periodicOrbit_name_realized c hx
        obtain ⟨b, hb⟩ := periodicOrbit_name_realized c hy
        exact ⟨a, b, hinj (ha.trans (heqn.trans hb.symm))⟩
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have hh : c (f^[k n x] x) = c (f^[k n y] y) := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        exact ⟨k n x, k n y, hinj hh⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchOneMap

-- BEGIN COMPLETE MODULE ComparisonProof.BenchActionJumps
section
                              
                                     
                                        
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private def diagonal (k : ℕ) : ℕ →+ Quadrant (k + 1) where
  toFun n _ := n
  map_zero' := rfl
  map_add' _ _ := rfl

private def quotientCoordinates (k : ℕ) : Quadrant (k + 1) →+ (Fin k → ℤ) where
  toFun a i := (a i.castSucc : ℤ) - a (Fin.last k)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp only [Pi.add_apply, Nat.cast_add]; ring

private def sectionPadding {k : ℕ} (g : Fin k → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (-g i).toNat)

private def quotientSection {k : ℕ} (g : Fin k → ℤ) : Quadrant (k + 1) :=
  Fin.lastCases (sectionPadding g) (fun i => (g i + sectionPadding g).toNat)

private theorem quotientSection_rightInverse (k : ℕ) :
    Function.RightInverse quotientSection (quotientCoordinates k) := by
  intro g
  funext i
  have hp : (-g i).toNat ≤ sectionPadding g :=
    Finset.le_sup (f := fun i => (-g i).toNat) (Finset.mem_univ i)
  have hgi : 0 ≤ g i + sectionPadding g := by omega
  change (quotientSection g i.castSucc : ℤ) - quotientSection g (Fin.last k) = g i
  simp only [quotientSection, Fin.lastCases_castSucc, Fin.lastCases_last, Int.toNat_of_nonneg hgi]
  omega

private theorem quotientCoordinates_align {k : ℕ} (a b : Quadrant (k + 1))
    (h : quotientCoordinates k a = quotientCoordinates k b) :
    ∃ u v : ℕ, a + diagonal k u = b + diagonal k v := by
  refine ⟨b (Fin.last k), a (Fin.last k), ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change a (Fin.last k) + b (Fin.last k) = b (Fin.last k) + a (Fin.last k)
    exact add_comm _ _
  · have hJ := congrFun h j
    change (a j.castSucc : ℤ) - a (Fin.last k) = (b j.castSucc : ℤ) - b (Fin.last k) at hJ
    change a j.castSucc + b (Fin.last k) = b j.castSucc + a (Fin.last k)
    omega

private theorem diagonal_cofinal {k : ℕ} (a : Quadrant (k + 1)) :
    ∃ u : ℕ, a ≤ diagonal k u :=
  ⟨Finset.univ.sup a, fun i => Finset.le_sup (f := a) (Finset.mem_univ i)⟩

private theorem diagonal_future_borelReducible {k : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (k + 1)) X]
    (hT : ∀ a : Quadrant (k + 1), Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (SubactionFuture (X := X) (diagonal k)) E1 := by
  let f : X → X := fun x => diagonal k 1 +ᵥ x
  have hf : Measurable f := hT _
  have hi (n : ℕ) (x : X) : f^[n] x = diagonal k n +ᵥ x := by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn]
      change diagonal k 1 +ᵥ (diagonal k n +ᵥ x) = diagonal k (n + 1) +ᵥ x
      rw [← add_vadd, ← map_add, add_comm 1 n]
  obtain ⟨c, hc, hv⟩ := bench_iteratedFuture_borelReducible_E1 f hf
  refine ⟨c, hc, fun x y => ?_⟩
  exact (show SubactionFuture (diagonal k) x y ↔ IteratedFuture f x y from by
    simp only [SubactionFuture, IteratedFuture, hi]).trans (hv x y)

/-- The subgroup of diagonal differences has quotient `ℤ^(d-1)`. -/
theorem bench_action_jump_upper {d : ℕ} (hd : 0 < d) {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X))
        (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelReducible (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  cases d with
  | zero => omega
  | succ k =>
    simpa only [Nat.succ_sub_one] using bench_quotient_jump_bounds hT
      (diagonal k) (quotientCoordinates k) quotientSection
      (quotientSection_rightInverse k) quotientCoordinates_align diagonal_cofinal
      (diagonal_future_borelReducible hT)

theorem bench_action_jump_strict {d : ℕ} (hd : 2 ≤ d) {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X))
        (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  obtain ⟨hBJ, hFS⟩ := bench_action_jump_upper (by omega : 0 < d) hT
  let i : Fin (d - 1) := ⟨0, by omega⟩
  letI : Infinite (Fin (d - 1) → ℤ) :=
    Infinite.of_injective (fun z : ℤ => fun _ => z) (fun _ _ h => congrFun h i)
  have hn := bench_e3_not_borelReducible_action hT
  exact ⟨⟨hBJ, fun h => hn ((bench_E3_borelReducible_bernoulliJump _).trans h)⟩,
    ⟨hFS, fun h => hn (bench_E3_borelReducible_friedmanStanleyJump.trans h)⟩⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchActionJumps

-- BEGIN COMPLETE MODULE ComparisonProof.BenchBoundedStrict
section
                                       
                                        
                                       

set_option autoImplicit false

open Set Filter Function Topology TopologicalSpace
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

private def SmallTail (I : Finset ℕ) (s : ℕ →₀ ℚ) : Prop :=
  VanishesOn I s ∧ ∀ i, |rationalVector s i| ≤ 1

private theorem overlap_open {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i)
    {s : ℕ →₀ ℚ} (hs : SmallTail I s) :
    ∃ V : Set UnitCube, IsOpen V ∧ V.Nonempty ∧
      ∀ h ∈ V, ∃ h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          cubeVector h = rationalVector s + cubeVector h' := by
  classical
  let V : Set UnitCube := Set.pi (↑I) W ∩
    ⋂ i ∈ s.support, {h | (h i).val - rationalVector s i ∈ Set.Ioo (-1 : ℝ) 1}
  have hVo : IsOpen V := (isOpen_set_pi I.finite_toSet (fun i _ => hW i)).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_Ioo.preimage (((continuous_apply i).comp continuous_cubeVector).sub continuous_const))
  have hS (i : ℕ) : -1 ≤ rationalVector s i ∧ rationalVector s i ≤ 1 :=
    abs_le.mp (hs.2 i)
  let h : UnitCube := fun i =>
    if i ∈ I then h₀ i else ⟨rationalVector s i / 2, by
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩⟩
  have hMem : h ∈ V := by
    constructor
    · intro i hi
      have hI := Finset.mem_coe.mp hi
      simpa [h, hI] using hh₀ i
    · simp only [mem_iInter, mem_setOf_eq]
      intro i hi
      have hI : i ∉ I := fun hm => (Finsupp.mem_support_iff.mp hi) (hs.1 i hm)
      rw [show (h i).val = rationalVector s i / 2 by simp [h, hI]]
      obtain ⟨hl, hu⟩ := hS i
      exact ⟨by linarith, by linarith⟩
  refine ⟨V, hVo, ⟨h, hMem⟩, ?_⟩
  intro g hg
  have hgI (i : ℕ) : (g i).val - rationalVector s i ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hi : i ∈ s.support
    · have hop := mem_iInter.mp (mem_iInter.mp hg.2 i) hi
      exact ⟨hop.1.le, hop.2.le⟩
    · simp [rationalVector, Finsupp.notMem_support_iff.mp hi, (g i).property]
  let g' : UnitCube := fun i => ⟨(g i).val - rationalVector s i, hgI i⟩
  refine ⟨g', hg.1, ?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : g' i = g i := Subtype.ext (by simp [g', rationalVector, hs.1 i hi'])
    exact heq ▸ hg.1 i hi
  · funext i
    change (g i).val = rationalVector s i + ((g i).val - rationalVector s i)
    ring

private theorem generic_overlap {I : Finset ℕ}
    {W : ℕ → Set (Set.Icc (-1 : ℝ) 1)} (hW : ∀ i, IsOpen (W i))
    {h₀ : UnitCube} (hh₀ : ∀ i, h₀ i ∈ W i) {D : Set RealSeq} (hD : D ∈ residual RealSeq) :
    ∀ᶠ x in residual RealSeq, ∀ s : ℕ →₀ ℚ, SmallTail I s →
      ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          x + cubeVector h ∈ D ∧ cubeVector h = rationalVector s + cubeVector h' := by
  letI : BaireSpace UnitCube := bench_unitCube_baire
  apply eventually_countable_forall.mpr
  intro s
  by_cases hs : SmallTail I s
  · obtain ⟨V, hVo, hVn, hV⟩ := overlap_open hW hh₀ hs
    have hSec : ∀ᶠ x in residual RealSeq,
        ∀ᶠ h in residual UnitCube, x + cubeVector h ∈ D :=
      bench_residual_sections
        (bench_preimage_residual continuous_cubeEndpoint isOpenMap_cubeEndpoint hD)
    filter_upwards [hSec] with x hx _
    obtain ⟨h, hhV, hhD⟩ := (dense_of_mem_residual hx).inter_open_nonempty V hVo hVn
    obtain ⟨h', hW₁, hW₂, heq⟩ := hV h hhV
    exact ⟨h, h', hW₁, hW₂, hhD, heq⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)

/-- Bounded differences cannot reduce to the finite-dimensional quadrant
shift. A fixed crop equation forces the same crop on a whole rational
tail of a generic input, then on its real closure within the continuity
domain. That closure contains sequences at unbounded distance. -/
theorem bench_boundedDifference_not_borelReducible_shift (d : ℕ) :
    ¬ BorelReducible BoundedDifference (ShiftRel d Cantor) := by
  classical
  rintro ⟨f, hf, hred⟩
  obtain ⟨D, hDG, hDd, hDf⟩ := bench_measurable_continuousOn_denseGdelta f hf
  have hD : D ∈ residual RealSeq := residual_of_dense_Gδ hDG hDd
  obtain ⟨U, V, x₀, h₀, a, b, hUo, hU₀, hVo, hV₀, hRect⟩ :=
    bench_cube_crop_rectangle f (fun x y => (hred x y).mp) hDG hDd hDf
  obtain ⟨I, W, hWo, hW₀, hWV⟩ := bench_open_cylinder hVo hV₀
  obtain ⟨J, Q, hQo, hQ₀, hQU⟩ := bench_open_cylinder hUo hU₀
  let K := I ∪ J
  have hGO := generic_overlap (I := I) hWo hW₀ hD
  have translated : ∀ᶠ x in residual RealSeq, ∀ t : ℕ →₀ ℚ,
      (x + rationalVector t ∈ D) ∧
      (∀ s : ℕ →₀ ℚ, SmallTail I s → ∃ h h' : UnitCube,
        h ∈ Set.pi (↑I) W ∧ h' ∈ Set.pi (↑I) W ∧
          (x + rationalVector t) + cubeVector h ∈ D ∧
            cubeVector h = rationalVector s + cubeVector h') := by
    apply eventually_countable_forall.mpr
    intro t
    let e := Homeomorph.addRight (rationalVector t)
    exact bench_preimage_residual e.continuous e.isOpenMap (Filter.Eventually.and hD hGO)
  have hSplice : ∀ᶠ x in residual RealSeq,
      ∀ᶠ y in residual RealSeq, spliceTail K x y ∈ D :=
    bench_residual_sections (bench_preimage_residual
      (continuous_spliceTail K) (isOpenMap_spliceTail K) hD)
  let U' := Set.pi (↑J) Q
  have hU'o : IsOpen U' := isOpen_set_pi J.finite_toSet (fun i _ => hQo i)
  have hU'n : U'.Nonempty := ⟨x₀, fun i _ => hQ₀ i⟩
  obtain ⟨x, hxU, hxT, hxS⟩ :=
    (dense_of_mem_residual (translated.and hSplice)).inter_open_nonempty U' hU'o hU'n
  have hxD : x ∈ D := by simpa [rationalVector_zero] using (hxT 0).1
  have stay {t : ℕ →₀ ℚ} (ht : VanishesOn K t) : x + rationalVector t ∈ U := by
    apply hQU
    intro i hi
    have hi' := Finset.mem_coe.mp hi
    have heq : (x + rationalVector t) i = x i := by
      simp [rationalVector, ht i (Finset.mem_union_right I hi')]
    rw [heq]
    exact hxU i hi
  have oneStep (t s : ℕ →₀ ℚ) (ht : VanishesOn K t) (hs : SmallTail K s) :
      forward a (f (x + rationalVector t)) =
        forward a (f (x + rationalVector (t + s))) := by
    have hsI : SmallTail I s :=
      ⟨fun i hi => hs.1 i (Finset.mem_union_left J hi), hs.2⟩
    obtain ⟨h, h', hhV, hh'V, hhD, heq⟩ := (hxT t).2 s hsI
    have hts : VanishesOn K (t + s) := by
      intro i hi
      simp [ht i hi, hs.1 i hi]
    have hEq : (x + rationalVector t) + cubeVector h =
        (x + rationalVector (t + s)) + cubeVector h' := by
      rw [heq, rationalVector_add]
      ac_rfl
    have hh'D : (x + rationalVector (t + s)) + cubeVector h' ∈ D := hEq ▸ hhD
    rw [hRect _ (stay ht) _ (hWV hhV) (hxT t).1 hhD,
      hRect _ (stay hts) _ (hWV hh'V) (hxT (t + s)).1 hh'D, hEq]
  have tailEqual (q : ℕ →₀ ℚ) (hq : VanishesOn K q) :
      forward a (f x) = forward a (f (x + rationalVector q)) := by
    obtain ⟨s, n, hs, hSmall, rfl⟩ := bench_rational_small_steps hq
    clear hq
    induction n with
    | zero => simp [rationalVector_zero]
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.trans (oneStep _ _ (vanishesOn_nsmul hs n) ⟨hs, hSmall⟩)
  obtain ⟨y, hyD, hyFar⟩ := (dense_of_mem_residual
    (hxS.and (bench_tail_generically_unbounded K x))).nonempty
  let z := spliceTail K x y
  have hzD : z ∈ D := hyD
  have hzFar : ¬ BoundedDifference x z := hyFar
  have hClose : z ∈ closure {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} :=
    bench_rational_tail_closure K x z (fun i hi => by simp [z, spliceTail, hi])
  have hfClosed : IsClosed {z' : D | forward a (f z'.val) = forward a (f x)} :=
    isClosed_eq ((forward_continuous a).comp
      (continuousOn_iff_continuous_restrict.mp hDf)) continuous_const
  obtain ⟨B, hB, hBEq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hfClosed
  have hSub : {z | ∃ q : ℕ →₀ ℚ, VanishesOn K q ∧ z = x + rationalVector q} ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Set.ext_iff.mp hBEq (⟨x + rationalVector q, (hxT q).1⟩ : D)).mpr
      (tailEqual q hq).symm
  have hzB := (closure_minimal hSub hB) hClose
  exact hzFar ((hred x z).mpr ⟨a, a,
    ((Set.ext_iff.mp hBEq (⟨z, hzD⟩ : D)).mp hzB).symm⟩)

theorem commonFutureBenchmarkBounds
    (d : ℕ) (hd : 2 ≤ d)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference ∧
      ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) := by
  obtain ⟨hBJ, hFS⟩ := bench_action_jump_strict hd hT
  exact ⟨hBJ, hFS, ⟨bench_action_borelReducible_boundedDifference hT,
    fun h => bench_boundedDifference_not_borelReducible_shift d (h.trans (bench_actionRel_cantor hT))⟩,
    bench_e3_not_borelReducible_action hT⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchBoundedStrict

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution
    (d : ℕ) (hd : 2 ≤ d)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference ∧
      ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds
  | apply @HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds <;> assumption

#print axioms solution
