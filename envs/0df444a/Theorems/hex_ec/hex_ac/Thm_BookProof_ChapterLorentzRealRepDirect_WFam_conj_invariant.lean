-- Prove2me | Theorems.hex_ec.hex_ac.Thm_BookProof_ChapterLorentzRealRepDirect_WFam_conj_invariant
-- name    : BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:40:01.903034+00:00
-- url     : https://prove2.me/theorems/ecacdab6-e445-4ddf-bb65-48fe114260e8
-- title:
--   `BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant` (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) (i : Fin 4) : (WFam i).map (conjL (castR S) (castR (cinv S))) ≤ WFam i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLorentzRealRepDirect`.
--
--   `BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant` (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) (i : Fin 4) : (WFam i).map (conjL (castR S) (castR (cinv S))) ≤ WFam i
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant`.

-- Generated from ChapterLorentzRealRepDirect.lean — theorem BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_85.hex_26.Def_ChapterLorentzRealRepDirect
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_32.hex_1d.Def_ChapterPinDoubleCover
open BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepDirect


open Matrix Module


open BookProof.ChapterLorentzRealRep BookProof.ChapterLorentzRealRepSum
open BookProof.ChapterLorentzRealRepFull
open BookProof.ChapterA3 BookProof.ChapterPinOmega

theorem BookProof.ChapterLorentzRealRepDirect.WFam_conj_invariant (S : Matrix (Fin 4) (Fin 4) ℤ) (hS : S ∈ Omega) (i : Fin 4) :
    (WFam i).map (conjL (castR S) (castR (cinv S))) ≤ WFam i := by sorry
