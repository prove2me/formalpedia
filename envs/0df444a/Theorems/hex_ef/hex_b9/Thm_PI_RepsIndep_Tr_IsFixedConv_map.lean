-- Prove2me | Theorems.hex_ef.hex_b9.Thm_PI_RepsIndep_Tr_IsFixedConv_map
-- name    : PI.RepsIndep.Tr.IsFixedConv_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:49:16.122428+00:00
-- url     : https://prove2.me/theorems/efb9af14-aa85-5af5-84eb-65c9f72ace5c
-- title:
--   Tr: Is Fixed Conv map
-- statement:
--   The Tr construction uses the Is Fixed Conv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L60-L73

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.RepsIndep.Tr.IsFixedConv_map {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) {Λ : Submodule (𝓞 E) S.V}
    {g : ℕ} {F : LFlag S r T} (h : IsFixedConv Λ g F) : IsFixedConv (Formalism.HermitianLatticesTheory.gmap γ Λ) g (mapL γ hγ F) := by sorry
