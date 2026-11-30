-- Prove2me | Theorems.hex_df.hex_ad.Thm_BookProof_CarlemanSimplex_mem_simplexF
-- name    : BookProof.CarlemanSimplex.mem_simplexF
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:45:26.090285+00:00
-- url     : https://prove2.me/theorems/dfadd187-1c06-4814-a7f4-2deeeb9143b4
-- title:
--   `BookProof.CarlemanSimplex.mem_simplexF` {d N : ℕ} {a : Fin d →₀ ℕ} : a ∈ simplexF d N ↔ deg a ≤ N
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanSimplex`.
--
--   `BookProof.CarlemanSimplex.mem_simplexF` {d N : ℕ} {a : Fin d →₀ ℕ} : a ∈ simplexF d N ↔ deg a ≤ N
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanSimplex.mem_simplexF`.

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.mem_simplexF
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Mathlib
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteCarleman
open BookProof.CarlemanSimplex



open Finset
open BookProof.HermiteCarleman BookProof.CarlemanTwoStep

noncomputable section

variable {d : ℕ}

theorem BookProof.CarlemanSimplex.mem_simplexF {d N : ℕ} {a : Fin d →₀ ℕ} : a ∈ simplexF d N ↔ deg a ≤ N := by sorry
