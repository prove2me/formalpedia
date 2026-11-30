-- Prove2me | Theorems.hex_f1.hex_d4.Thm_BookProof_FarisLavineOnly_sqSumOp_esa_farisLavine
-- name    : BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:20:07.541114+00:00
-- url     : https://prove2.me/theorems/f1d4358b-8fcc-4ef5-b788-daffa7da71cc
-- title:
--   `BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine` (kappa : Fin D → ℝ) (v : R → Fin D → ℝ) : EssentiallySelfAdjointOn (polyGaussCore (d := D)) (sqSumOp kappa v)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFarisLavineOnly`.
--
--   `BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine` (kappa : Fin D → ℝ) (v : R → Fin D → ℝ) : EssentiallySelfAdjointOn (polyGaussCore (d := D)) (sqSumOp kappa v)
--
--   Formalization note: Lean 4 identifier `BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine`.

-- Generated from ChapterFarisLavineOnly.lean — theorem BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_2a.hex_af.Def_ChapterFarisLavineOnly
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore
open BookProof.QgOuterFock
open BookProof.QgOuterFockCoreFL


open scoped ENNReal

noncomputable section


open BookProof.FarisLavine


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]


variable (d : CoreData F)







open Finset
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL

variable {D : ℕ} {R : Type} [Fintype R]

theorem BookProof.FarisLavineOnly.sqSumOp_esa_farisLavine (kappa : Fin D → ℝ) (v : R → Fin D → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := D)) (sqSumOp kappa v) := by sorry
