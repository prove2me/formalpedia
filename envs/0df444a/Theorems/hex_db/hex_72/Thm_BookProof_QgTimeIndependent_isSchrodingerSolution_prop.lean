-- Prove2me | Theorems.hex_db.hex_72.Thm_BookProof_QgTimeIndependent_isSchrodingerSolution_prop
-- name    : BookProof.QgTimeIndependent.isSchrodingerSolution_prop
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T23:28:48.116582+00:00
-- url     : https://prove2.me/theorems/db72aa16-3fc8-420a-aa14-bc1d6064f8b5
-- title:
--   `BookProof.QgTimeIndependent.isSchrodingerSolution_prop` (T : UnboundedSelfAdjoint E) (s : ℝ) (x : T.domain) : IsSchrodingerSolution T (fun r : ℝ => prop T r s (x : E))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTimeIndependentFlow`.
--
--   `BookProof.QgTimeIndependent.isSchrodingerSolution_prop` (T : UnboundedSelfAdjoint E) (s : ℝ) (x : T.domain) : IsSchrodingerSolution T (fun r : ℝ => prop T r s (x : E))
--
--   Formalization note: Lean 4 identifier `BookProof.QgTimeIndependent.isSchrodingerSolution_prop`.

-- Generated from ChapterQgTimeIndependentFlow.lean — theorem BookProof.QgTimeIndependent.isSchrodingerSolution_prop
import Mathlib
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
open BookProof.ChapterSirkTrotterKato
open BookProof.ChapterStoneResolvent
open BookProof.ChapterStoneResolvent
open BookProof.QgTimeIndependent



open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem BookProof.QgTimeIndependent.isSchrodingerSolution_prop (T : UnboundedSelfAdjoint E) (s : ℝ) (x : T.domain) :
    IsSchrodingerSolution T (fun r : ℝ => prop T r s (x : E)) := by sorry
