-- Prove2me | Theorems.hex_e2.hex_13.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25
-- name    : P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:55:32.386461+00:00
-- url     : https://prove2.me/theorems/e213c740-fd74-440c-a524-2c3f2c6539be
-- title:
--   P2 M Global Theory FGDepth Char Bound is Int V add  0382807f8b25: P2 M Global Theory FGDepth Char Bound is Int V add  0382807f8b25
-- statement:
--   The P2 M Global Theory FGDepth Char Bound is Int V add  0382807f8b25 construction uses the P2 M Global Theory FGDepth Char Bound is Int V add  0382807f8b25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntProdRename.lean#L15-L17

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]

theorem P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25 {v : AddValuation C (WithTop ℝ)} {x y : C} (hx : IsIntV v x) (hy : IsIntV v y) :
    IsIntV v (x + y) := by sorry

alias «GlobalTheory».«FGDepth».«CharBound».«isIntV_add'» := P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25
