-- Prove2me | Theorems.hex_df.hex_91.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_BB
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.loc_BB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:54:22.805399+00:00
-- url     : https://prove2.me/theorems/df91924b-5945-4cb9-892b-3b6446af3fad
-- title:
--   Normal Form Relations: loc BB
-- statement:
--   The Normal Form Relations construction uses the loc BB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L148-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L148-L166

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.loc_BB (hM : MA.IsModelLevel P (MA.DQ P) L) {b : MA.A P (MA.DQ P)} (hb : b ∈ BB P L) : b ∈ locAlg P := by sorry
