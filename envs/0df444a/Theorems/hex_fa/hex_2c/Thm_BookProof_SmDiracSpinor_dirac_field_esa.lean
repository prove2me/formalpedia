-- Prove2me | Theorems.hex_fa.hex_2c.Thm_BookProof_SmDiracSpinor_dirac_field_esa
-- name    : BookProof.SmDiracSpinor.dirac_field_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:29:06.964692+00:00
-- url     : https://prove2.me/theorems/fa2c7a17-ecf5-44d2-865e-1bbe861109ab
-- title:
--   `BookProof.SmDiracSpinor.dirac_field_esa` {om : Fin 4 → ℝ} {c0 : ℝ} (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) : EssentiallySelfAdjointOn (fullDom 4) ((onFull (smFermiHam (diracOnePartic
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmDiracSpinor`.
--
--   `BookProof.SmDiracSpinor.dirac_field_esa` {om : Fin 4 → ℝ} {c0 : ℝ} (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) : EssentiallySelfAdjointOn (fullDom 4) ((onFull (smFermiHam (diracOneParticle k m1 m2) (0 : Matrix (Fin 4) (Fin 4) ℂ) 0)).comp (Submodule.inclusion (le_refl (fullDom 4))))
--
--   Formalization note: Lean 4 identifier `BookProof.SmDiracSpinor.dirac_field_esa`.

-- Generated from ChapterSmDiracSpinor.lean — theorem BookProof.SmDiracSpinor.dirac_field_esa
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_1d.hex_45.Def_ChapterSmDiracSpinor
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
open BookProof.SmCar
open BookProof.SmDiracYukawa
open BookProof.SmDiracSpinor



open Matrix
open BookProof.ChapterCPTHamiltonian BookProof.SmCar BookProof.SmDiracYukawa
open BookProof.FarisLavine

noncomputable section

variable {k : Fin 3 → ℝ} {m1 m2 : ℝ}

theorem BookProof.SmDiracSpinor.dirac_field_esa {om : Fin 4 → ℝ} {c0 : ℝ} (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) :
    EssentiallySelfAdjointOn (fullDom 4)
      ((onFull (smFermiHam (diracOneParticle k m1 m2) (0 : Matrix (Fin 4) (Fin 4) ℂ) 0)).comp
        (Submodule.inclusion (le_refl (fullDom 4)))) := by sorry
