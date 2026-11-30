-- Prove2me | Theorems.hex_f5.hex_23.Thm_BookProof_HermiteExpWall_psi_apply
-- name    : BookProof.HermiteExpWall.psi_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:09:43.947005+00:00
-- url     : https://prove2.me/theorems/f5231f47-81db-4321-8df3-4ca758c4e0e4
-- title:
--   `BookProof.HermiteExpWall.psi_apply` (N : ℕ) (x : ℝ) : psi N x = x ^ N * gaussH x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.psi_apply` (N : ℕ) (x : ℝ) : psi N x = x ^ N * gaussH x
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.psi_apply`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.psi_apply
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.GhostField
open BookProof.HermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.psi_apply (N : ℕ) (x : ℝ) : psi N x = x ^ N * gaussH x := by sorry
