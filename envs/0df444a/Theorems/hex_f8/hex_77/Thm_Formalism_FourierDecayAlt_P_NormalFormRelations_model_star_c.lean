-- Prove2me | Theorems.hex_f8.hex_77.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_c
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:37:50.731721+00:00
-- url     : https://prove2.me/theorems/f8774a48-b14d-517f-986d-1a37226a09b5
-- title:
--   Normal Form Relations: model star c
-- statement:
--   The Normal Form Relations construction uses the model star c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L142-L153

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_c (hM : MA.IsModelLevel P (MA.DQ P) L) (l : Fin P.r) :
    star (L.p l) = -L.pb l ∧ star (L.c l) = L.cb l ∧ star (L.ci l) = L.cbi l := by sorry
