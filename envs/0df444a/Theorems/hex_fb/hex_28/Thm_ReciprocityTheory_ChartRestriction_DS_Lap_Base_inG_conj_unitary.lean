-- Prove2me | Theorems.hex_fb.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_inG_conj_unitary
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.inG_conj_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:32:18.613795+00:00
-- url     : https://prove2.me/theorems/fb28be6d-094e-50d9-baa3-b8f8a64f1448
-- title:
--   Base: in G conj unitary
-- statement:
--   The Base construction uses the in G conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/InvMulSelfOfMemIndefiniteUnitary.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/InvMulSelfOfMemIndefiniteUnitary.lean#L51-L67

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.inG_conj_unitary {ε : Fin n → Bool} {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε)
    (hX : inG ε X) : inG ε (g * X * g⁻¹) := by sorry
