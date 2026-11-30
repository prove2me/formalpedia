-- Prove2me | Theorems.hex_fb.hex_8d.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInfl___surjective_2abb4045dbf7
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInfl___surjective_2abb4045dbf7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:26.671755+00:00
-- url     : https://prove2.me/theorems/fb8d2320-525e-5b5c-a52f-79fbec804c6a
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field layer Infl   surjective 2abb4045dbf7: P2 M Reciprocity Theory Discrete Groups Local Class Field layer Infl   surjective 2abb4045dbf7
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field layer Infl   surjective 2abb4045dbf7 construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field layer Infl   surjective 2abb4045dbf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InflationH2InjectiveOfSameRamification.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InflationH2InjectiveOfSameRamification.lean#L174-L178

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInfl___surjective_2abb4045dbf7 {L L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : L ≤ L')
    [(subG p K L).Normal] [(subG p K L').Normal] : Surjective (layerInfl (K := K) h).φ := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«layerInfl_φ_surjective» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_layerInfl___surjective_2abb4045dbf7
