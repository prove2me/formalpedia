-- Prove2me | Theorems.hex_e5.hex_d1.Thm_Formalism_MainNotions_G_CmpJ_val_zpow
-- name    : Formalism.MainNotions.G.CmpJ.val_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:44:05.47466+00:00
-- url     : https://prove2.me/theorems/e5d175c8-f203-5b6a-8ad1-450bdd5f4675
-- title:
--   Cmp J: val zpow
-- statement:
--   The Cmp J construction uses the val zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L45-L56

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]

theorem Formalism.MainNotions.G.CmpJ.val_zpow (val : AddValuation LL (WithTop ℤ)) {x : LL} {m : ℤ} (hx : val x = (m : WithTop ℤ)) (n : ℤ) :
    val (x ^ n) = ((n * m : ℤ) : WithTop ℤ) := by sorry
