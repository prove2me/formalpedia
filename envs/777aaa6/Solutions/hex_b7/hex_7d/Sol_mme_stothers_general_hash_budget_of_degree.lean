-- Prove2me | solution 1 for mme_stothers_general_hash_budget_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @allychan327
-- created : 2026-09-08T17:18:36.979246+00:00
-- url     : https://prove2.me/submissions/69fad5fb-8319-4eec-be89-ea492025fdf0

import Definitions.hex_3e.hex_72.Def_mme_stothers_general_affine_hash
import Theorems.hex_db.hex_f4.Thm_mme_stothers_general_hash_incidence_sums
import Theorems.hex_4c.hex_d2.Thm_mme_stothers_general_hash_retained_vertex_closed
import Theorems.hex_98.hex_4d.Thm_mme_finite_collision_budget_averaging_real
import Theorems.hex_fe.hex_bb.Thm_mme_CW_2376_aggregate_budget_of_normalized_margin

open MME BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000


namespace MME.StothersFourth

private theorem genHash_state_universe_card
    (base : Fin 10 → ℕ) (m p : ℕ) [Fact p.Prime] :
    (genHashStateUniverse base m p).card =
      p ^ (genOuterLength base m + 2) := by
  classical
  simp only [genHashStateUniverse, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [show genOuterLength base m + 2 =
      (genOuterLength base m + 1) + 1 by omega]
  exact (pow_succ p (genOuterLength base m + 1)).symm


/-- A uniform per-mode completion-degree bound controls all directed
target--ambient collisions by `3 * |T| * D`. -/
private theorem genHash_collision_universe_card_of_degree
    (base : Fin 10 → ℕ) (m D : ℕ)
    (hdeg : ∀ i : Fin 3, ∀ a ∈ genHashAllTargetEdges base m,
      ((genHashMarginalUniverse base m).filter
        (fun b ↦ b.1 i = a.1 i)).card ≤ D) :
    (genHashAllTargetAmbientCollisions base m).card ≤
      3 * (genHashAllTargetEdges base m).card * D := by
  classical
  let U := genHashMarginalUniverse base m
  let T := genHashAllTargetEdges base m
  let C := genHashAllTargetAmbientCollisions base m
  let star (i : Fin 3) (a : GenMarginalSupportedAddress base m) :=
    U.filter (fun b ↦ b.1 i = a.1 i)
  let Ci (i : Fin 3) := T.biUnion (fun a ↦
    (star i a).image (fun b ↦ (a, b)))
  let CU := (Finset.univ : Finset (Fin 3)).biUnion Ci
  have hsubset : C ⊆ CU := by
    intro ab hab
    have hfull := hab
    simp only [C, genHashAllTargetAmbientCollisions,
      genTargetAmbientCollisions, Finset.mem_filter,
      Finset.mem_product] at hfull
    obtain ⟨⟨haT, hbU⟩, _hne, i, hi⟩ := hfull
    simp only [CU, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    simp only [Ci, Finset.mem_biUnion]
    refine ⟨ab.1, haT, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨ab.2, ?_, rfl⟩
    simp only [star, Finset.mem_filter]
    exact ⟨hbU, hi.symm⟩
  calc
    C.card ≤ CU.card := Finset.card_le_card hsubset
    _ ≤ ∑ i : Fin 3, (Ci i).card := by
      simpa only [CU]
        using (Finset.card_biUnion_le :
          CU.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin 3)), (Ci i).card)
    _ ≤ ∑ i : Fin 3, ∑ a ∈ T, (star i a).card := by
      apply Finset.sum_le_sum
      intro i _hi
      calc
        (Ci i).card ≤ ∑ a ∈ T,
            ((star i a).image (fun b ↦ (a, b))).card := by
          simpa only [Ci] using (Finset.card_biUnion_le :
            (T.biUnion (fun a ↦
              (star i a).image (fun b ↦ (a, b)))).card ≤
              ∑ a ∈ T, ((star i a).image (fun b ↦ (a, b))).card)
        _ ≤ ∑ a ∈ T, (star i a).card := by
          apply Finset.sum_le_sum
          intro a _ha
          exact Finset.card_image_le
    _ ≤ ∑ i : Fin 3, ∑ a ∈ T, D := by
      apply Finset.sum_le_sum
      intro i _hi
      apply Finset.sum_le_sum
      intro a ha
      exact hdeg i a ha
    _ = 3 * T.card * D := by simp [mul_assoc]

/-- Aggregate incidence bounds select one vertex-closed hash state with the
requested real target surplus. -/
private theorem genHash_budget_select
    (base : Fin 10 → ℕ) (hbase : ∀ r, 0 < base r) (m p : ℕ) (hm : 0 < m) [Fact p.Prime]
    (hp9 : 9 ≤ p) (hpodd : Odd p)
    (S : Finset ℕ) (hSrange : S ⊆ Finset.range (p / 2))
    (hSfree : ThreeAPFree (S : Set ℕ)) (L : ℝ)
    (hbudget :
      (p : ℝ) ^ (genOuterLength base m + 2) * L +
          ((genHashAllTargetAmbientCollisions base m).card : ℝ) *
            (p : ℝ) ^ genOuterLength base m ≤
        ((genHashAllTargetEdges base m).card : ℝ) *
          (S.card : ℝ) * (p : ℝ) ^ genOuterLength base m) :
    ∃ q : (Fin (genOuterLength base m + 1) → ZMod p) × ZMod p,
      let E := genHashEdgesAtState base m p S q
      GenMarginalVertexClosed E ∧
        ((genTargetAmbientCollisions E).card : ℝ) + L ≤
          ((genExactTargetEdges E).card : ℝ) := by
  classical
  let good :
      ((Fin (genOuterLength base m + 1) → ZMod p) × ZMod p) → ℕ :=
    fun q ↦ (genExactTargetEdges
      (genHashEdgesAtState base m p S q)).card
  let bad :
      ((Fin (genOuterLength base m + 1) → ZMod p) × ZMod p) → ℕ :=
    fun q ↦ (genTargetAmbientCollisions
      (genHashEdgesAtState base m p S q)).card
  have hinc := mme_stothers_general_hash_incidence_sums
    base hbase m p hm hp9 hpodd S hSrange
  have hgoodNat :
      (∑ q, good q) =
        (genHashAllTargetEdges base m).card * S.card *
          p ^ genOuterLength base m := by
    simpa only [good, genHashStateUniverse,
      Finset.sum_const_zero] using hinc.1
  have hbadNat :
      (∑ q, bad q) ≤
        (genHashAllTargetAmbientCollisions base m).card *
          p ^ genOuterLength base m := by
    simpa only [bad, genHashStateUniverse,
      Finset.sum_const_zero] using hinc.2
  have hgoodReal :
      (∑ q, (good q : ℝ)) =
        ((genHashAllTargetEdges base m).card : ℝ) *
          (S.card : ℝ) * (p : ℝ) ^ genOuterLength base m := by
    exact_mod_cast hgoodNat
  have hbadReal :
      (∑ q, (bad q : ℝ)) ≤
        ((genHashAllTargetAmbientCollisions base m).card : ℝ) *
          (p : ℝ) ^ genOuterLength base m := by
    exact_mod_cast hbadNat
  have hcard :
      Fintype.card
          ((Fin (genOuterLength base m + 1) → ZMod p) × ZMod p) =
        p ^ (genOuterLength base m + 2) := by
    simpa only [genHashStateUniverse, Finset.card_univ] using
      genHash_state_universe_card base m p
  have havgBudget :
      (Fintype.card
          ((Fin (genOuterLength base m + 1) → ZMod p) × ZMod p) : ℝ) * L +
          ∑ q, (bad q : ℝ) ≤
        ∑ q, (good q : ℝ) := by
    calc
      (Fintype.card
          ((Fin (genOuterLength base m + 1) → ZMod p) × ZMod p) : ℝ) * L +
          ∑ q, (bad q : ℝ) ≤
          (p : ℝ) ^ (genOuterLength base m + 2) * L +
            ((genHashAllTargetAmbientCollisions base m).card : ℝ) *
              (p : ℝ) ^ genOuterLength base m := by
        rw [hcard]
        push_cast
        simpa only [add_comm] using add_le_add_left hbadReal
          ((p : ℝ) ^ (genOuterLength base m + 2) * L)
      _ ≤ ((genHashAllTargetEdges base m).card : ℝ) *
            (S.card : ℝ) * (p : ℝ) ^ genOuterLength base m := hbudget
      _ = ∑ q, (good q : ℝ) := hgoodReal.symm
  obtain ⟨q, hq⟩ :=
    mme_finite_collision_budget_averaging_real good bad L havgBudget
  refine ⟨q, ?_, ?_⟩
  · exact mme_stothers_general_hash_retained_vertex_closed
      base m p S q.2 (fun k ↦ q.1 k.castSucc) hpodd hSrange hSfree
  · exact hq

/- The reusable interface between a target-star factorization, a uniform
ambient degree bound, and the concrete affine-hash implementation. -/
end MME.StothersFourth

open MME.StothersFourth

theorem solution
    (base : Fin 10 → ℕ) (hbase : ∀ r, 0 < base r) (m p D Dstar : ℕ) (hm : 0 < m) [Fact p.Prime]
    (hp9 : 9 ≤ p) (hpodd : Odd p)
    (S : Finset ℕ) (hSrange : S ⊆ Finset.range (p / 2))
    (hSfree : ThreeAPFree (S : Set ℕ))
    (V loss : ℝ) (hV : 0 ≤ V)
    (hT : ((genHashAllTargetEdges base m).card : ℝ) =
      V * (Dstar : ℝ))
    (hdeg : ∀ i : Fin 3, ∀ a ∈ genHashAllTargetEdges base m,
      ((genHashMarginalUniverse base m).filter
        (fun b ↦ b.1 i = a.1 i)).card ≤ D)
    (hmargin :
      (p : ℝ) ^ 2 * loss + 3 * (Dstar : ℝ) * (D : ℝ) ≤
        (Dstar : ℝ) * (S.card : ℝ)) :
    ∃ E : Finset (GenMarginalSupportedAddress base m),
      GenMarginalVertexClosed E ∧
        ((genTargetAmbientCollisions E).card : ℝ) + V * loss ≤
          ((genExactTargetEdges E).card : ℝ) := by
  let N := genOuterLength base m
  have hCnat : (genHashAllTargetAmbientCollisions base m).card ≤
      3 * (genHashAllTargetEdges base m).card * D :=
    genHash_collision_universe_card_of_degree base m D hdeg
  have hC :
      ((genHashAllTargetAmbientCollisions base m).card : ℝ) * (p : ℝ) ^ N ≤
        3 * ((genHashAllTargetEdges base m).card : ℝ) * (D : ℝ) *
          (p : ℝ) ^ N := by
    have hc' :
        ((genHashAllTargetAmbientCollisions base m).card : ℝ) ≤
          3 * ((genHashAllTargetEdges base m).card : ℝ) * (D : ℝ) := by
      exact_mod_cast hCnat
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have haggregate :=
    mme_CW_2376_aggregate_budget_of_normalized_margin
      (N + 1) p (genHashAllTargetEdges base m).card S.card D Dstar
      V loss (by omega) hV hT hmargin
  have haggregate' :
      (p : ℝ) ^ (N + 2) * (V * loss) +
          3 * ((genHashAllTargetEdges base m).card : ℝ) * (D : ℝ) *
            (p : ℝ) ^ N ≤
        ((genHashAllTargetEdges base m).card : ℝ) * (S.card : ℝ) *
          (p : ℝ) ^ N := by
    simpa only [Nat.add_assoc, Nat.add_sub_cancel] using haggregate
  have hbudget :
      (p : ℝ) ^ (N + 2) * (V * loss) +
          ((genHashAllTargetAmbientCollisions base m).card : ℝ) *
            (p : ℝ) ^ N ≤
        ((genHashAllTargetEdges base m).card : ℝ) * (S.card : ℝ) *
          (p : ℝ) ^ N := by
    have hcadd := add_le_add_left hC
      ((p : ℝ) ^ (N + 2) * (V * loss))
    have hcadd' :
        (p : ℝ) ^ (N + 2) * (V * loss) +
            ((genHashAllTargetAmbientCollisions base m).card : ℝ) *
              (p : ℝ) ^ N ≤
          (p : ℝ) ^ (N + 2) * (V * loss) +
            3 * ((genHashAllTargetEdges base m).card : ℝ) * (D : ℝ) *
              (p : ℝ) ^ N := by
      simpa only [add_comm] using hcadd
    exact hcadd'.trans haggregate'
  obtain ⟨q, hclosed, hsurplus⟩ :=
    genHash_budget_select base hbase m p hm hp9 hpodd S hSrange hSfree
      (V * loss) (by simpa only [N] using hbudget)
  exact ⟨genHashEdgesAtState base m p S q, hclosed, hsurplus⟩


