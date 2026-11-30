-- Prove2me | Theorems.hex_e9.hex_ac.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_fn
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_fn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:40:34.714684+00:00
-- url     : https://prove2.me/theorems/e9acad70-2c5c-4af1-9630-4d9c3de8dc4a
-- title:
--   Normal Form Relations: mul By fn
-- statement:
--   The Normal Form Relations construction uses the mul By fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L345-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L345-L346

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_fn (g gb : MA.SmQ P.r P.TT) : MulBy (MA.sc P (MA.DQ P) ((MA.DQ P).fnP g gb)) (MA.evQ P g) := by sorry
