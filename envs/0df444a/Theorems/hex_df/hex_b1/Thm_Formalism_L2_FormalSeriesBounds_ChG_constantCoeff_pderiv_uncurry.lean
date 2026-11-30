-- Prove2me | Theorems.hex_df.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_ChG_constantCoeff_pderiv_uncurry
-- name    : Formalism.L2.FormalSeriesBounds.ChG.constantCoeff_pderiv_uncurry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T05:11:06.00835+00:00
-- url     : https://prove2.me/theorems/dfb1c9e9-4664-5c98-88d8-23695113f0c8
-- title:
--   Ch G: constant Coeff pderiv uncurry
-- statement:
--   The Ch G construction uses the constant Coeff pderiv uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffPderivUncurry.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffPderivUncurry.lean#L87-L94

import Definitions.hex_ac.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieChar
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_84.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_MfactMulCoeffMvExpLinF
import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.ChG
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
open VP

theorem Formalism.L2.FormalSeriesBounds.ChG.constantCoeff_pderiv_uncurry (χ : PS C 1 dd) (i : Fin dd) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C i (un1 χ)) = dlogC χ i := by sorry
