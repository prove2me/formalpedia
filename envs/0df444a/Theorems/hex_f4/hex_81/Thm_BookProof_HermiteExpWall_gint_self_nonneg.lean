-- Prove2me | Theorems.hex_f4.hex_81.Thm_BookProof_HermiteExpWall_gint_self_nonneg
-- name    : BookProof.HermiteExpWall.gint_self_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:11:25.119982+00:00
-- url     : https://prove2.me/theorems/f4817739-1713-452a-8be8-b2204a1ce411
-- title:
--   `BookProof.HermiteExpWall.gint_self_nonneg` (q : Polynomial ℝ) : 0 ≤ gint (q * q)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.gint_self_nonneg` (q : Polynomial ℝ) : 0 ≤ gint (q * q)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.gint_self_nonneg`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.gint_self_nonneg
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteCore
open BookProof.QgHermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.gint_self_nonneg (q : Polynomial ℝ) : 0 ≤ gint (q * q) := by sorry
