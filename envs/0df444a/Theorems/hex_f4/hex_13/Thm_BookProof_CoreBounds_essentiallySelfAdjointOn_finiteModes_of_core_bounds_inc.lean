-- Prove2me | Theorems.hex_f4.hex_13.Thm_BookProof_CoreBounds_essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc
-- name    : BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T20:17:02.815493+00:00
-- url     : https://prove2.me/theorems/f413b416-6daa-4bee-9bc2-29593a2329b8
-- title:
--   `BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc` (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) (H₀ : lpFiniteModes ι →ₗ[ℂ] L2I ι) (A B : ℝ) (hB : 0 ≤ B)...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoreBoundsEsa`.
--
--   `BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc` (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) (H₀ : lpFiniteModes ι →ₗ[ℂ] L2I ι) (A B : ℝ) (hB : 0 ≤ B) (hsym : ∀ u v : lpFiniteModes ι, (inner ℂ (H₀ u) ((v : L2I ι)) : ℂ) = inner ℂ ((u : L2I ι)) (H₀ v)) (hA : CoreRelBound c H₀ A) (hcomm : ∀ u : lpFiniteModes ι, |(-2 : ℝ) * (inner ℂ (H₀ u) ((diagMax c (inclC c u) : L2I ι)) : ℂ).im| ≤ B * (inner ℂ ((u : L2I ι)) ((diagMax c (inclC c u) : L2I ι)) : ℂ).re) : EssentiallySelfAdjointOn (lpFiniteModes ι) H₀
--
--   Formalization note: Lean 4 identifier `BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc`.
--
--   Replaces the unuploadable node `BookProof_CoreBounds_essentiallySelfAdjointOn_finiteModes_of_core_bounds`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterCoreBoundsEsa.lean — theorem BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.CoreBounds



open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.OperatorSeries
open Filter Topology

noncomputable section

variable {ι : Type*} {c : ι → ℝ}

variable (H₀ : lpFiniteModes ι →ₗ[ℂ] L2I ι) (A : ℝ)

theorem BookProof.CoreBounds.essentiallySelfAdjointOn_finiteModes_of_core_bounds_inc
    (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) (H₀ : lpFiniteModes ι →ₗ[ℂ] L2I ι) (A B : ℝ) (hB : 0 ≤ B)
    (hsym : ∀ u v : lpFiniteModes ι,
      (inner ℂ (H₀ u) ((v : L2I ι)) : ℂ) = inner ℂ ((u : L2I ι)) (H₀ v))
    (hA : CoreRelBound c H₀ A)
    (hcomm : ∀ u : lpFiniteModes ι,
      |(-2 : ℝ) * (inner ℂ (H₀ u) ((diagMax c (inclC c u) : L2I ι)) : ℂ).im|
        ≤ B * (inner ℂ ((u : L2I ι)) ((diagMax c (inclC c u) : L2I ι)) : ℂ).re) :
    EssentiallySelfAdjointOn (lpFiniteModes ι) H₀ := by sorry
