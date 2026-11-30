-- Prove2me | Theorems.hex_e3.hex_e8.Thm_BookProof_ChapterFreeFieldBornFiberSpectrum_unifDist_mem_simplex
-- name    : BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:32:42.010893+00:00
-- url     : https://prove2.me/theorems/e3e89428-437f-4263-b0ad-bfad5debf253
-- title:
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex` {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : unifDist n k ∈ stdSimplex ℝ (Fin n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberSpectrum`.
--
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex` {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : unifDist n k ∈ stdSimplex ℝ (Fin n)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex`.

-- Generated from ChapterFreeFieldBornFiberSpectrum.lean — theorem BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Mathlib
import Definitions.hex_19.hex_d6.Def_ChapterFreeFieldBornFiberSpectrum
open BookProof.ChapterFreeFieldBornFiberSpectrum


open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberTwo
open BookProof.ChapterFreeFieldBornFiberBounds


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberSpectrum.unifDist_mem_simplex {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    unifDist n k ∈ stdSimplex ℝ (Fin n) := by sorry
