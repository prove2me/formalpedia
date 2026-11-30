-- Prove2me | Theorems.hex_e1.hex_65.Thm_BookProof_HermiteExpWall_memLp_psi
-- name    : BookProof.HermiteExpWall.memLp_psi
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:10:52.971692+00:00
-- url     : https://prove2.me/theorems/e1658931-6d85-4c49-a07a-4437d93e0cb5
-- title:
--   `BookProof.HermiteExpWall.memLp_psi` (N : ℕ) : MemLp (psi N) 2 volume
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.memLp_psi` (N : ℕ) : MemLp (psi N) 2 volume
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.memLp_psi`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.memLp_psi
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.GhostField
open BookProof.HermiteCore
open BookProof.QgHermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.memLp_psi (N : ℕ) : MemLp (psi N) 2 volume := by sorry
