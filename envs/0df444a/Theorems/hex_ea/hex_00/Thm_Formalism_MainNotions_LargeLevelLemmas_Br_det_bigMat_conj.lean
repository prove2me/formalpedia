-- Prove2me | Theorems.hex_ea.hex_00.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_bigMat_conj
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:51:00.376533+00:00
-- url     : https://prove2.me/theorems/ea00d73b-7d18-5cf9-8610-fab015af9085
-- title:
--   Br: det big Mat conj
-- statement:
--   The Br construction uses the det big Mat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L50-L56

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {R K : Type*} [CommRing K] {g n d : Type*} [Fintype g] [DecidableEq g] [Fintype n]
  [DecidableEq n] [Fintype d] [DecidableEq d]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_conj (F : R → Matrix n n K) (Cm : Matrix d n K) (Cm' : Matrix n d K)
    (h1 : Cm * Cm' = 1) (h2 : Cm' * Cm = 1) (Θ : Matrix g g R) :
    (bigMat (fun a => Cm * F a * Cm') Θ).det = (bigMat F Θ).det := by sorry
