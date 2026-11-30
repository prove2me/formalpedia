-- Prove2me | solution 1 for KServer.workFnU_dual_quasiconvex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-09-01T05:45:19.031735+00:00
-- url     : https://prove2.me/submissions/b6a127d8-7666-40d4-830e-b8f91ef853a7

import Mathlib
import Definitions.hex_6d.hex_48.Def_KServer_workfunctionU
import Theorems.hex_8f.hex_6f.Thm_KServer_workFnU_quasiconvex

open KServer

/-- **The dual functional inherits quasiconvexity, with the same alignment.** -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (s : M) (X Y : Config k M) :
    ∃ π : Equiv.Perm (Fin k), ∀ t : Finset (Fin k),
      (workFnU C₀ σ (fun i => if i ∈ t then X i else Y (π i))
          - ∑ i, dist s ((fun i => if i ∈ t then X i else Y (π i)) i))
        + (workFnU C₀ σ (fun i => if i ∈ t then Y (π i) else X i)
          - ∑ i, dist s ((fun i => if i ∈ t then Y (π i) else X i) i))
      ≤ (workFnU C₀ σ X - ∑ i, dist s (X i))
        + (workFnU C₀ σ Y - ∑ i, dist s (Y i)) := by
  obtain ⟨π, hπ⟩ := workFnU_quasiconvex k hk M C₀ σ X Y
  refine ⟨π, fun t => ?_⟩
  have hq := hπ t
  have hsum : (∑ i, dist s ((fun i => if i ∈ t then X i else Y (π i)) i))
      + (∑ i, dist s ((fun i => if i ∈ t then Y (π i) else X i) i))
      = (∑ i, dist s (X i)) + ∑ i, dist s (Y i) := by
    have hperm : (∑ i, dist s (Y (π i))) = ∑ i, dist s (Y i) :=
      Fintype.sum_equiv π (fun i => dist s (Y (π i))) (fun i => dist s (Y i)) (fun i => rfl)
    rw [← hperm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ t <;> simp [hi, add_comm]
  linarith
