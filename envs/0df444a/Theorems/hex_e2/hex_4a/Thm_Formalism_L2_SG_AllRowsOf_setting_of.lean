-- Prove2me | Theorems.hex_e2.hex_4a.Thm_Formalism_L2_SG_AllRowsOf_setting_of
-- name    : Formalism.L2.SG.AllRowsOf.setting_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:55.226374+00:00
-- url     : https://prove2.me/theorems/e24a7043-2e7e-5a0f-96bf-fdd6edadc099
-- title:
--   All Rows Of: setting of
-- statement:
--   The All Rows Of construction uses the setting of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L708-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L708-L712

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.AllRowsOf.setting_of {I : AutInst} {n₀ : ℕ} {A b : ℝ} {lam : NumberField.InfinitePlace I.F → Fin I.n → ℝ}
    {μf : Measure I.Gf} {g g₀ : ℕ} {e : I.Gf → ℂ} (hB : SetBase I n₀ A b lam g g₀) (hA : I.IsAdmIdem μf g g₀ e) :
    Formalism.MainNotions.PlaceDegreeData.HidaSetting I n₀ A b lam μf g g₀ e := by sorry
