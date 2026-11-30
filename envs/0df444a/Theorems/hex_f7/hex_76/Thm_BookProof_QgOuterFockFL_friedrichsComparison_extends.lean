-- Prove2me | Theorems.hex_f7.hex_76.Thm_BookProof_QgOuterFockFL_friedrichsComparison_extends
-- name    : BookProof.QgOuterFockFL.friedrichsComparison_extends
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:07:14.705189+00:00
-- url     : https://prove2.me/theorems/f7768a99-f43a-4f78-bdae-8dff1776b985
-- title:
--   `BookProof.QgOuterFockFL.friedrichsComparison_extends` [CompleteSpace F] (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (x : P.dom) : ∃ h : (x : F) ∈ (friedrichsComparison P hde
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.friedrichsComparison_extends` [CompleteSpace F] (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) (x : P.dom) : ∃ h : (x : F) ∈ (friedrichsComparison P hdense).dom, (friedrichsComparison P hdense).op ⟨(x : F), h⟩ = P.op x
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.friedrichsComparison_extends`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.friedrichsComparison_extends
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.QgOuterFockFL


open scoped ENNReal


open BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.HashimotoShiftInvert
open BookProof.QgHermiteOscillator
open BookProof.HermiteProductCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QgOuterFockFL.friedrichsComparison_extends [CompleteSpace F] (P : PosSymOp F)
    (hdense : Dense (P.dom : Set F)) (x : P.dom) :
    ∃ h : (x : F) ∈ (friedrichsComparison P hdense).dom,
      (friedrichsComparison P hdense).op ⟨(x : F), h⟩ = P.op x := by sorry
