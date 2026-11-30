-- Prove2me | Theorems.hex_de.hex_9f.Thm_BookProof_FriedrichsCanonical_exists_formExt_eq
-- name    : BookProof.FriedrichsCanonical.exists_formExt_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:37:06.052148+00:00
-- url     : https://prove2.me/theorems/de9f3574-3900-4f7b-b66e-0c5eda28b018
-- title:
--   `BookProof.FriedrichsCanonical.exists_formExt_eq` {P : PosSymOp F} {v : F} (hv : v ∈ formDomain P) : ∃ k : FormSpace P, formExt P k = v
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.exists_formExt_eq` {P : PosSymOp F} {v : F} (hv : v ∈ formDomain P) : ∃ k : FormSpace P, formExt P k = v
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.exists_formExt_eq`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.exists_formExt_eq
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

theorem BookProof.FriedrichsCanonical.exists_formExt_eq {P : PosSymOp F} {v : F} (hv : v ∈ formDomain P) :
    ∃ k : FormSpace P, formExt P k = v := by sorry
