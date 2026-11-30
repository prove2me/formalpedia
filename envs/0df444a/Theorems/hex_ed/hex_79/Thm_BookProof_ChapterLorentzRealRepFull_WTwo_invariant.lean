-- Prove2me | Theorems.hex_ed.hex_79.Thm_BookProof_ChapterLorentzRealRepFull_WTwo_invariant
-- name    : BookProof.ChapterLorentzRealRepFull.WTwo_invariant
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:42:13.360556+00:00
-- url     : https://prove2.me/theorems/ed7972ee-e6d2-412b-9dc4-b339536fe7db
-- title:
--   `BookProof.ChapterLorentzRealRepFull.WTwo_invariant` (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) : WTwo.map (conjL (castR S) (castR (cinv S))) ≤ WTwo
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLorentzRealRepFull`.
--
--   `BookProof.ChapterLorentzRealRepFull.WTwo_invariant` (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) : WTwo.map (conjL (castR S) (castR (cinv S))) ≤ WTwo
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLorentzRealRepFull.WTwo_invariant`.

-- Generated from ChapterLorentzRealRepFull.lean — theorem BookProof.ChapterLorentzRealRepFull.WTwo_invariant
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepFull


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module

theorem BookProof.ChapterLorentzRealRepFull.WTwo_invariant (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) :
    WTwo.map (conjL (castR S) (castR (cinv S))) ≤ WTwo := by sorry
