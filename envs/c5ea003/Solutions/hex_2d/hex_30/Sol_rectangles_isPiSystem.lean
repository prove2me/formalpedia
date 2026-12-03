-- Prove2me | solution 1 for rectangles_isPiSystem
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:37:23.871317+00:00
-- url     : https://prove2.me/submissions/a930ca0c-69d6-4079-a1ad-0a56fafdff7a

import Mathlib.MeasureTheory.PiSystem

set_option autoImplicit false

theorem solution {m : ℕ} {α : Type*} [MeasurableSpace α] :
    IsPiSystem {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by
  rintro S ⟨B, hB, rfl⟩ T ⟨C, hC, rfl⟩ _
  refine ⟨fun i => B i ∩ C i, fun i => (hB i).inter (hC i), ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hxC⟩ i
    exact ⟨hxB i, hxC i⟩
  · intro hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
