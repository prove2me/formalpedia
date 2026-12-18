-- Prove2me | Theorems.hex_f3.hex_30.Thm_GlobalTheory_PD_PullMap_injOn_erase_swap
-- name    : GlobalTheory.PD.PullMap.injOn_erase_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:41:00.156543+00:00
-- url     : https://prove2.me/theorems/f330d455-6dbd-57ce-acf4-c9cbc34c1a69
-- title:
--   Pull Map: inj On erase swap
-- statement:
--   The Pull Map construction uses the inj On erase swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FlatHermRootLineDegree.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FlatHermRootLineDegree.lean#L115-L124

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.PullMap
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

theorem GlobalTheory.PD.PullMap.injOn_erase_swap {τ : κ → ι} {t : Finset κ} {a b : κ} (hb : b ∈ t) (hab : a ≠ b)
    (he : τ a = τ b) (h : Set.InjOn τ (t.erase a)) : Set.InjOn τ (t.erase b) := by sorry
