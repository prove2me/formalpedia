-- Prove2me | Theorems.hex_f7.hex_59.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_BB_span
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.BB_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:16.522052+00:00
-- url     : https://prove2.me/theorems/f75961e1-556c-5ff9-8223-533237f970a3
-- title:
--   Normal Form Relations: BB span
-- statement:
--   The Normal Form Relations construction uses the BB span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L165-L167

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.BB_span {b : MA.A P (MA.DQ P)} (hb : b ∈ BB P L) :
    b ∈ Submodule.span ℂ (Submonoid.closure (MA.bddSet P L) : Set (MA.A P (MA.DQ P))) := by sorry
