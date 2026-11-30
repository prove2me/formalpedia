-- Prove2me | Theorems.hex_e7.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fhSig_toMK
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.fhSig_toMK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:28:58.447667+00:00
-- url     : https://prove2.me/theorems/e77540f5-a0f9-5881-a39a-681a1af6a0f5
-- title:
--   HW: fh Sig to MK
-- statement:
--   The HW construction uses the fh Sig to MK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCA.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCA.lean#L29-L31

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

theorem ReciprocityTheory.ChartRestriction.DS.HW.fhSig_toMK (τ : KG ε →* unitary (V →L[ℂ] V)) (k : KG ε) :
    fhSig τ (toMK k) = ((τ k : unitary (V →L[ℂ] V)) : V →L[ℂ] V) := by sorry
