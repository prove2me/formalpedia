-- Prove2me | Theorems.hex_f9.hex_95.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul_apply
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.io_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:50:10.864403+00:00
-- url     : https://prove2.me/theorems/f995c2e7-afee-5762-a081-d757c7de74c6
-- title:
--   Normal Form Relations: io mul apply
-- statement:
--   The Normal Form Relations construction uses the io mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L366-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L366-L367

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
variable {S : Type} [Fintype S] [DecidableEq S]
omit [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.io_mul_apply (x : A) (M : SlopeTestRemainingChoices S A) (i j : Ix S) : ((io x : SlopeTestRemainingChoices S A) * M) i j = x * M i j := by sorry
