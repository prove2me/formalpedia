-- Prove2me | solution 1 for Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:41:03.743642+00:00
-- url     : https://prove2.me/submissions/86005db1-0cff-4926-ad7d-3b05d4c4d590

import Mathlib.MeasureTheory.MeasurableSpace.Basic

set_option autoImplicit false

universe u v w

theorem solution {ι : Type u} [Nonempty ι] {α : Type v} {β : Type w}
    {f : α → β} (hf : Function.Surjective f) (m : ι → MeasurableSpace β) :
    iInf (fun i => MeasurableSpace.comap f (m i)) =
      MeasurableSpace.comap f (iInf m) := by
  classical
  apply le_antisymm
  · intro s hs
    have hsall := MeasurableSpace.measurableSet_iInf.mp hs
    let i₀ : ι := Classical.arbitrary ι
    obtain ⟨t, ht, he⟩ := MeasurableSpace.measurableSet_comap.mp (hsall i₀)
    apply MeasurableSpace.measurableSet_comap.mpr
    refine ⟨t, MeasurableSpace.measurableSet_iInf.mpr ?_, he⟩
    intro i
    obtain ⟨u, hu, heu⟩ := MeasurableSpace.measurableSet_comap.mp (hsall i)
    have htu : t = u := by
      apply Set.ext
      intro y
      obtain ⟨x, rfl⟩ := hf y
      change x ∈ f ⁻¹' t ↔ x ∈ f ⁻¹' u
      rw [he, heu]
    rw [htu]
    exact hu
  · exact le_iInf fun i => MeasurableSpace.comap_mono (iInf_le m i)
