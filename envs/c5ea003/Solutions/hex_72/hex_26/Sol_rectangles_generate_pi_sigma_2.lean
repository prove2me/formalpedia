-- Prove2me | solution 2 for rectangles_generate_pi_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:37:57.173498+00:00
-- url     : https://prove2.me/submissions/9696af05-663c-4960-8308-9b8cce24fb4b

import Mathlib.MeasureTheory.MeasurableSpace.Pi

set_option autoImplicit false

theorem solution {m : ℕ} {α : Type*} [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (Fin m → α)) =
    MeasurableSpace.generateFrom {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by
  have hrect :
      {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
        (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} =
      Set.pi Set.univ ''
        (Set.pi Set.univ (fun (_ : Fin m) => {S : Set α | MeasurableSet S})) := by
    ext S
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨B, ?_, ?_⟩
      · intro i _
        exact hB i
      · ext x
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_setOf_eq]
    · rintro ⟨B, hB, rfl⟩
      refine ⟨B, fun i => hB i (Set.mem_univ i), ?_⟩
      ext x
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_setOf_eq]
  rw [hrect]
  exact (generateFrom_pi (ι := Fin m) (α := fun _ => α)).symm
