-- Prove2me | Theorems.hex_ef.hex_42.Thm_P2M_GlobalTheory_TwU_LowGen_le_order_subst__75373ec4e241
-- name    : P2M_GlobalTheory_TwU_LowGen_le_order_subst__75373ec4e241
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:48.800101+00:00
-- url     : https://prove2.me/theorems/ef425173-a782-4b57-85bb-3b7530b2471d
-- title:
--   P2 M Global Theory Tw U Low Gen le order subst  75373ec4e241: P2 M Global Theory Tw U Low Gen le order subst  75373ec4e241
-- statement:
--   The P2 M Global Theory Tw U Low Gen le order subst  75373ec4e241 construction uses the P2 M Global Theory Tw U Low Gen le order subst  75373ec4e241 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorLowerBoundOfPlaceBoundWitt.lean#L11-L18

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_33.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MonomialParamAsLogSeriesStatement
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowCoefficientsOfParameterCoefficientsStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorLowerBoundOfPlaceBoundWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LowGen

theorem P2M_GlobalTheory_TwU_LowGen_le_order_subst__75373ec4e241 {σ τ K : Type} [Finite σ] [Field K] {a : σ → MvPowerSeries τ K}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (f : MvPowerSeries σ K) :
    f.order ≤ (MvPowerSeries.subst a f).order := by sorry

alias «GlobalTheory».«TwU».«LowGen».«le_order_subst'» := P2M_GlobalTheory_TwU_LowGen_le_order_subst__75373ec4e241
