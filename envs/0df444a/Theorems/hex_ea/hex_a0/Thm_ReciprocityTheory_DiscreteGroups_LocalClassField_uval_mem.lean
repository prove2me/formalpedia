-- Prove2me | Theorems.hex_ea.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_mem
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.uval_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:01:53.380476+00:00
-- url     : https://prove2.me/theorems/eaa00f81-4df6-4c77-9997-21cabe4797d9
-- title:
--   Local Class Field: uval mem
-- statement:
--   The Local Class Field construction uses the uval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandF.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandF.lean#L54-L57

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_96.hex_84.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandE
import Definitions.hex_8b.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandF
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
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [(subG p K L).Normal]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.uval_mem (h : K ≤ L) (w : (layerU p K L).V) : uval w ∈ L := by sorry
