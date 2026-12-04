-- Prove2me | Theorems.hex_f9.hex_90.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_letter_mem
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.letter_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:50:11.915777+00:00
-- url     : https://prove2.me/theorems/f9909c05-1076-556b-bdbd-be54c0fad76a
-- title:
--   Normal Form Relations: letter mem
-- statement:
--   The Normal Form Relations construction uses the letter mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L482-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L482-L530

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.letter_mem (H : NFHypA L st B K) (hS : IsStarLevel L) (l : Letter ℂ S) (w : List (Letter ℂ S))
    (hf : IsFrame L (ofWord L st w)) (hY : star l.pt = l.pt) (i : Fin 2) (e e' : Ix S) :
    TL.letterCol L st l w i e e' ∈ NFs L B L.Di 1 := by sorry
