-- Prove2me | Theorems.hex_f8.hex_e3.Thm_BookProof_ChapterWeylSl2_Sl2Rep_codim_one
-- name    : BookProof.ChapterWeylSl2.Sl2Rep.codim_one
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:40:54.685713+00:00
-- url     : https://prove2.me/theorems/f8e3ebbd-65f4-4577-928c-c3bbdecc5ff2
-- title:
--   `BookProof.ChapterWeylSl2.Sl2Rep.codim_one` : ∀ (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Sl2Rep V) (phi : V →ₗ[ℂ] ℂ) (v0 : V), phi v0 = 1 → (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWeylSl2`.
--
--   `BookProof.ChapterWeylSl2.Sl2Rep.codim_one` : ∀ (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Sl2Rep V) (phi : V →ₗ[ℂ] ℂ) (v0 : V), phi v0 = 1 → (∀ v, phi (R.E v) = 0) → (∀ v, phi (R.F v) = 0) → (∀ v, phi (R.H v) = 0) → Module.finrank ℂ (LinearMap.ker phi) ≤ n → ∃ v : V, phi v = 1 ∧ R.E v = 0 ∧ R.F v = 0 ∧ R.H v = 0
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterWeylSl2.Sl2Rep.codim_one`.

-- Generated from ChapterWeylSl2.lean — theorem BookProof.ChapterWeylSl2.Sl2Rep.codim_one
import Mathlib
import Definitions.hex_c0.hex_6c.Def_ChapterWeylSl2
import Definitions.hex_c3.hex_be.Def_ChapterDoubleSlit
import Definitions.hex_0a.hex_eb.Def_ChapterGleasonPureMixed
open BookProof.ChapterDoubleSlit
open BookProof.ChapterGleasonPureMixed
open BookProof.ChapterWeylSl2
open BookProof.ChapterWeylSl2



universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

variable (R : Sl2Rep V)
variable {R}
variable {R : Sl2Rep V}

theorem BookProof.ChapterWeylSl2.Sl2Rep.codim_one : ∀ (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : Sl2Rep V) (phi : V →ₗ[ℂ] ℂ) (v0 : V), phi v0 = 1 →
    (∀ v, phi (R.E v) = 0) → (∀ v, phi (R.F v) = 0) → (∀ v, phi (R.H v) = 0) →
    Module.finrank ℂ (LinearMap.ker phi) ≤ n →
    ∃ v : V, phi v = 1 ∧ R.E v = 0 ∧ R.F v = 0 ∧ R.H v = 0 := by sorry
