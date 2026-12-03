-- Prove2me | solution 1 for KServer.sturdyL1_zero_bounded_surpriseC
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:05.190154+00:00
-- url     : https://prove2.me/submissions/50378643-03d9-4963-8872-b2032dea64d9

import Mathlib
import Definitions.hex_40.hex_11.Def_KServer_sturdy
import Definitions.hex_45.hex_dd.Def_KServer_chunk_slow_decrement_cond

set_option autoImplicit false
universe u
open KServer

private theorem punit_cost_zero (E : EvaderAlgorithm PUnit.{u + 1})
    (σ : List (Set PUnit.{u + 1})) : E.cost σ = 0 := by
  unfold EvaderAlgorithm.cost
  change (∑ j ∈ Finset.range σ.length, (0 : ℝ)) = 0
  simp

private theorem punit_bailCost_zero (E : EvaderAlgorithm PUnit.{u + 1})
    (bail : List (Set PUnit.{u + 1}) → Bool)
    (h χ : List (Set PUnit.{u + 1})) : E.bailCost bail h χ 0 = 0 := by
  unfold EvaderAlgorithm.bailCost
  split <;> simp [EvaderAlgorithm.costOn, punit_cost_zero]

private theorem punit_offline_le_zero (σ : List (Set PUnit.{u + 1})) :
    evaderOfflineCost PUnit.unit σ ≤ 0 := by
  unfold evaderOfflineCost
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro c ⟨P, hP, rfl⟩
    change (0 : ℝ) ≤ ∑ j ∈ Finset.range σ.length, (0 : ℝ)
    simp
  · refine ⟨fun _ => PUnit.unit, ?_, ?_⟩
    · constructor
      · rfl
      · intro j hj
        rcases hj with ⟨x, hx⟩
        cases x
        exact hx
    · change (0 : ℝ) = ∑ j ∈ Finset.range σ.length, (0 : ℝ)
      simp

private noncomputable def witness :
    ChunkSystemB PUnit.{u + 1} PUnit.unit PUnit.unit (-2) 0 (-2) 0 0 where
  Ω := Bool
  P := fun _ => 1 / 2
  m := 2
  hist := fun n ω => if n = 0 then 0 else if ω then 1 else 0
  chunk := fun _ _ => [{PUnit.unit}]
  size := fun ω i => if i.val = 0 then 0 else if ω then 0 else -2
  hP := by intro ω; norm_num
  hPsum := by norm_num [Fintype.sum_bool]
  hm := by decide
  hm0 := by decide
  href := by
    intro i j hij ω ω' hh
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simpa [hi, hj] using hh
  hadapt := by intro i ω ω' hh; rfl
  hsmeas := by
    intro i ω ω' hh
    fin_cases i <;> cases ω <;> cases ω' <;> simp_all
  hne := by
    intro ω i S hS
    simp only [List.mem_singleton] at hS
    subst S
    exact Set.singleton_nonempty _
  hlast := by intro ω; simp [List.ofFn_succ]
  hopt := by intro ω; exact punit_offline_le_zero _
  hsize := by
    intro ω i
    split_ifs <;> norm_num
  hcost := by
    intro i ω E bail
    simp only [punit_bailCost_zero, mul_zero, Finset.sum_const_zero]
    apply mul_nonpos_of_nonpos_of_nonneg
    · split_ifs <;> norm_num
    · apply Finset.sum_nonneg
      intro ω' hω'
      norm_num
  htotal := by norm_num [Fintype.sum_bool, Fin.sum_univ_two]

private theorem witness_sturdy : witness.SturdyL1 0 0 := by
  apply ChunkSystemB.sturdyL1_zero_of_h0triv
  intro ω ω'
  rfl

private theorem witness_future_zero (ω : witness.Ω) :
    witness.condFuture 0 ω = -1 := by
  change ((∑ a ∈ (Finset.univ : Finset Bool).filter (fun _ => (0 : ℕ) = 0),
      (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun i => 0 ≤ i.val),
        (if i.val = 0 then 0 else if a then 0 else -2)) /
    ∑ a ∈ (Finset.univ : Finset Bool).filter (fun _ => (0 : ℕ) = 0), (1 / 2 : ℝ)) = -1
  norm_num [Finset.sum_filter, Fintype.sum_bool, Fin.sum_univ_two]

private theorem witness_future_one_false : witness.condFuture 1 false = -2 := by
  change ((∑ a ∈ (Finset.univ : Finset Bool).filter
        (fun a => (if a then (1 : ℕ) else 0) = 0),
      (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun i => 1 ≤ i.val),
        (if i.val = 0 then 0 else if a then 0 else -2)) /
    ∑ a ∈ (Finset.univ : Finset Bool).filter
      (fun a => (if a then (1 : ℕ) else 0) = 0), (1 / 2 : ℝ)) = -2
  norm_num [Finset.sum_filter, Fintype.sum_bool, Fin.sum_univ_two]
  have hcard : (Finset.filter (fun x : Bool => x = false) {true, false}).card = 1 := by
    decide
  norm_num [hcard]

private theorem witness_future_one_true : witness.condFuture 1 true = 0 := by
  change ((∑ a ∈ (Finset.univ : Finset Bool).filter
        (fun a => (if a then (1 : ℕ) else 0) = 1),
      (1 / 2 : ℝ) * ∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun i => 1 ≤ i.val),
        (if i.val = 0 then 0 else if a then 0 else -2)) /
    ∑ a ∈ (Finset.univ : Finset Bool).filter
      (fun a => (if a then (1 : ℕ) else 0) = 1), (1 / 2 : ℝ)) = 0
  norm_num [Finset.sum_filter, Fintype.sum_bool, Fin.sum_univ_two]

private theorem witness_window_true : witness.windowMass 0 1 true = 0 := by
  change (∑ i ∈ (Finset.univ : Finset (Fin 2)).filter
      (fun i => 0 ≤ i.val ∧ i.val < 1),
    (if i.val = 0 then (0 : ℝ) else 0)) = 0
  norm_num [Finset.sum_filter, Fin.sum_univ_two]

theorem solution : ¬ (∀ {X : Type} [MetricSpace X] {s t : X}
    {cLo cHi total price : ℝ} {mLo : ℕ} (m : ℕ)
    (C : ChunkSystemB X s t cLo cHi total price mLo)
    (hcHi : 0 ≤ cHi) (hst : C.SturdyL1 m 0),
    C.BoundedSurpriseC cHi) := by
  intro h
  have hs := h 0 witness (by norm_num) witness_sturdy
  have hb := hs 0 1 true (by omega)
  rw [witness_window_true, witness_future_zero, witness_future_one_true] at hb
  norm_num at hb
