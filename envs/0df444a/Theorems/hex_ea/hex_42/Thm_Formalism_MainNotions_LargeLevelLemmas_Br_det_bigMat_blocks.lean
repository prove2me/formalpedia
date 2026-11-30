-- Prove2me | Theorems.hex_ea.hex_42.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_bigMat_blocks
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_blocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:50:45.195377+00:00
-- url     : https://prove2.me/theorems/ea4297d3-844f-5ab9-a44f-d0f93e55f31c
-- title:
--   Br: det big Mat blocks
-- statement:
--   The Br construction uses the det big Mat blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L70-L81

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

theorem Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_blocks {r t : Type*} [Fintype r] [DecidableEq r] [Fintype t] [DecidableEq t]
    (Fρ : R → Matrix r r K) (Fχ : t → R → K) (Θ : Matrix g g R) :
    (bigMat (fun a => fromBlocks (Fρ a) 0 0 (diagonal fun c => Fχ c a)) Θ).det =
      (bigMat Fρ Θ).det * ∏ c, (Matrix.of fun p q => Fχ c (Θ p q)).det := by sorry
