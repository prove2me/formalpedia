-- Prove2me | Theorems.hex_e6.hex_89.Thm_BookProof_ChapterGravityPolymomentum_proj_sub
-- name    : BookProof.ChapterGravityPolymomentum.proj_sub
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T13:02:42.247827+00:00
-- url     : https://prove2.me/theorems/e6898609-c905-4ac7-885a-4ad260b2f4de
-- title:
--   `BookProof.ChapterGravityPolymomentum.proj_sub` (v : Fin 4 → ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) : proj v (M - N) = proj v M - proj v N
-- statement:
--   Prove the following Lean 4 theorem from `ChapterGravityPolymomentum`.
--
--   `BookProof.ChapterGravityPolymomentum.proj_sub` (v : Fin 4 → ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) : proj v (M - N) = proj v M - proj v N
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterGravityPolymomentum.proj_sub`.

-- Generated from ChapterGravityPolymomentum.lean — theorem BookProof.ChapterGravityPolymomentum.proj_sub
import Mathlib
import Definitions.hex_78.hex_a9.Def_ChapterGravityPolymomentum
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterElectroweakFieldStrength
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityPolymomentum



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector

theorem BookProof.ChapterGravityPolymomentum.proj_sub (v : Fin 4 → ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    proj v (M - N) = proj v M - proj v N := by sorry
