-- Prove2me | solution 1 for Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:39:47.037741+00:00
-- url     : https://prove2.me/submissions/13829d47-8c4e-4ea6-ad9d-1aceefe91b6f

import Mathlib.Data.Set.Image

set_option autoImplicit false

theorem solution {α β : Type*} {f : α → β}
    (hf : Function.Surjective f) :
    Function.Injective (fun (s : Set β) => f ⁻¹' s) := by
  intro s t h
  apply Set.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  change (a ∈ f ⁻¹' s ↔ a ∈ f ⁻¹' t)
  exact Iff.of_eq (congrArg (fun u : Set α => a ∈ u) h)
