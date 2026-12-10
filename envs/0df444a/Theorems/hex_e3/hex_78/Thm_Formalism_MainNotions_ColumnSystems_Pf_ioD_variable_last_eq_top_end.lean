-- Prove2me | Theorems.hex_e3.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_variable_last_eq_top_end
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioD_variable_last_eq_top_end
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:50:45.29665+00:00
-- url     : https://prove2.me/theorems/e3789aae-3970-539f-a033-63271abd9c76
-- title:
--   Pf: io D variable last eq top end
-- statement:
--   The Pf construction uses the io D variable last eq top end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L43-L49

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.ioD_variable_last_eq_top_end (j : Fin (numSeg X.TT)) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t
      (Fin.last (BDk C0 CE1 CE2 mu X β j).T.t))) = MvPolynomial.X ((topEnd X j, true), 0) := by sorry
