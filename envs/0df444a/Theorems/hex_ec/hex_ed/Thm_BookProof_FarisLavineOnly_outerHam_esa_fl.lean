-- Prove2me | Theorems.hex_ec.hex_ed.Thm_BookProof_FarisLavineOnly_outerHam_esa_fl
-- name    : BookProof.FarisLavineOnly.outerHam_esa_fl
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:53:27.735199+00:00
-- url     : https://prove2.me/theorems/ecedeb6c-16d0-4d08-9ff4-85795c39512c
-- title:
--   `BookProof.FarisLavineOnly.outerHam_esa_fl` (F : SqFamily) : EssentiallySelfAdjointOn (outerCore F.dim) F.outerHam
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFarisLavineOnly`.
--
--   `BookProof.FarisLavineOnly.outerHam_esa_fl` (F : SqFamily) : EssentiallySelfAdjointOn (outerCore F.dim) F.outerHam
--
--   Formalization note: Lean 4 identifier `BookProof.FarisLavineOnly.outerHam_esa_fl`.

-- Generated from ChapterFarisLavineOnly.lean — theorem BookProof.FarisLavineOnly.outerHam_esa_fl
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_2a.hex_af.Def_ChapterFarisLavineOnly
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore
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
open BookProof.SqSumOuterFamily

theorem BookProof.FarisLavineOnly.outerHam_esa_fl (F : SqFamily) :
    EssentiallySelfAdjointOn (outerCore F.dim) F.outerHam := by sorry
