-- Prove2me | solution 1 for KServer.workFnU_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-31T17:30:43.057556+00:00
-- url     : https://prove2.me/submissions/9300fcf3-affe-4474-a5bc-9971f2911601

import Mathlib
import Definitions.hex_6d.hex_48.Def_KServer_workfunctionU
import Theorems.hex_26.hex_5d.Thm_KServer_workFnU_perm
import Theorems.hex_8f.hex_6f.Thm_KServer_workFnU_quasiconvex
import Theorems.hex_6c.hex_e1.Thm_KServer_workFn_rec_le
import Theorems.hex_84.hex_0d.Thm_KServer_workFn_lipschitz
import Theorems.hex_39.hex_5e.Thm_KServer_workFn_rec_ge
import Theorems.hex_89.hex_26.Thm_KServer_workFn_covered
import Theorems.hex_1b.hex_6d.Thm_KServer_workFn_mono
import Theorems.hex_1d.hex_f0.Thm_KServer_workFn_approx_offlineCost

open KServer

private theorem wfU_le {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) (π : Equiv.Perm (Fin k)) :
    workFnU C₀ σ X ≤ workFn C₀ σ (X ∘ π) :=
  ciInf_le (Finite.bddBelow_range _) π

private theorem wfU_exists {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) : ∃ π : Equiv.Perm (Fin k), workFn C₀ σ (X ∘ π) = workFnU C₀ σ X :=
  exists_eq_ciInf_of_finite

private theorem wfU_self {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) : workFnU C₀ σ X ≤ workFn C₀ σ X := by
  simpa using wfU_le C₀ σ X 1

private theorem mc_perm {k : ℕ} {M : Type} [MetricSpace M] (Y Z : Config k M)
    (π : Equiv.Perm (Fin k)) :
    moveCost (Y ∘ (π : Equiv.Perm (Fin k))) (Z ∘ (π : Equiv.Perm (Fin k))) = moveCost Y Z := by
  unfold moveCost
  exact Fintype.sum_equiv π (fun i => dist (Y (π i)) (Z (π i))) (fun j => dist (Y j) (Z j))
    (fun i => rfl)

private theorem sum_perm {k : ℕ} {M : Type} [MetricSpace M] (v : M) (Y : Config k M)
    (π : Equiv.Perm (Fin k)) : ∑ i, dist v (Y (π i)) = ∑ i, dist v (Y i) :=
  Fintype.sum_equiv π (fun i => dist v (Y (π i))) (fun i => dist v (Y i)) (fun i => rfl)

/-- **The Lipschitz property of the unified work function.** -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (X Y : Config k M) :
    workFnU C₀ σ X ≤ workFnU C₀ σ Y + moveCost Y X := by
  obtain ⟨π, hπ⟩ := wfU_exists C₀ σ Y
  have h1 : workFnU C₀ σ X ≤ workFn C₀ σ (X ∘ (π : Equiv.Perm (Fin k))) := wfU_le C₀ σ X π
  have h2 := workFn_lipschitz k hk M C₀ σ (X ∘ (π : Equiv.Perm (Fin k)))
    (Y ∘ (π : Equiv.Perm (Fin k)))
  rw [hπ, mc_perm Y X π] at h2
  linarith
