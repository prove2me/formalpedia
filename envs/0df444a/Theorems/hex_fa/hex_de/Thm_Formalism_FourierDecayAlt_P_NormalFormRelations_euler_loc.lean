-- Prove2me | Theorems.hex_fa.hex_de.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_euler_loc
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.euler_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:06.365043+00:00
-- url     : https://prove2.me/theorems/fade07ab-321a-4cc4-9131-2bf68c44d6ff
-- title:
--   Normal Form Relations: euler loc
-- statement:
--   The Normal Form Relations construction uses the euler loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L45-L55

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.euler_loc (v : M.Var P.r) {U : Set (MA.E P.r)} (hU : IsOpen U) (f : MA.SmQ P.r P.TT)
    (hf : ∀ q : MA.Qp P.r P.TT, q.1 ∈ U → MA.evQ P f q = 0) (q : MA.Qp P.r P.TT) (hq : q.1 ∈ U) :
    MA.evQ P (MA.eulerQ v f) q = 0 := by sorry
