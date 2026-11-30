-- Prove2me | Theorems.hex_e2.hex_83.Thm_Formalism_MainNotions_BridgeVolRatio_kg_pos_fin
-- name    : Formalism.MainNotions.BridgeVolRatio.kg_pos_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:12:48.208083+00:00
-- url     : https://prove2.me/theorems/e2837a44-11df-5351-86da-0d5d96234d27
-- title:
--   Bridge Vol Ratio: kg pos fin
-- statement:
--   The Bridge Vol Ratio construction uses the kg pos fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeVolRatio.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeVolRatio.lean#L26-L36

import Definitions.hex_75.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeVolRatio
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.BridgeDeepQ
open scoped ENNReal TensorProduct

theorem Formalism.MainNotions.BridgeVolRatio.kg_pos_fin (X : CData) (hH : X.μf.IsHaarMeasure) {g : ℕ} (hg : 1 ≤ g) :
    0 < X.μf (X.I.Kg g) ∧ X.μf X.I.Kset < ∞ := by sorry
