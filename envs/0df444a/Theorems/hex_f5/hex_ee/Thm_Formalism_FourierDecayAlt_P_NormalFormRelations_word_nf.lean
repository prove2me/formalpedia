-- Prove2me | Theorems.hex_f5.hex_ee.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_word_nf
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.word_nf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:29:00.001004+00:00
-- url     : https://prove2.me/theorems/f5ee067a-dcff-5012-86ce-d4a4324b4fdf
-- title:
--   Normal Form Relations: word nf
-- statement:
--   The Normal Form Relations construction uses the word nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L538-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L538-L559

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.word_nf (hWS : TL.WordStep) (H : NFHypA L st B K) (hA : TL.AHyp L st) (w : List (Letter ℂ S))
    (hw : admitted st w) (e : Ix S) :
    ((ofWord L st w).F * TL.bTA L w) e e1 ∈ NFs L B (L.Di ^ w.length) w.length := by sorry
