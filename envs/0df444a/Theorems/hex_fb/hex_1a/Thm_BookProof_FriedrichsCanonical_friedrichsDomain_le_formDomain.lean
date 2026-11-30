-- Prove2me | Theorems.hex_fb.hex_1a.Thm_BookProof_FriedrichsCanonical_friedrichsDomain_le_formDomain
-- name    : BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:37:28.10341+00:00
-- url     : https://prove2.me/theorems/fb1a6d90-0b7c-403a-878a-6d4fc58db6ca
-- title:
--   `BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain` (P : PosSymOp F) : friedrichsDomain P ≤ formDomain P
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain` (P : PosSymOp F) : friedrichsDomain P ≤ formDomain P
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.FriedrichsCanonical.friedrichsDomain_le_formDomain (P : PosSymOp F) :
    friedrichsDomain P ≤ formDomain P := by sorry
