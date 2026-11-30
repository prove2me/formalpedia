-- Prove2me | Theorems.hex_f6.hex_18.Thm_SYK_CLT_Setting_interactionCard_tendsto
-- name    : SYK.CLT.Setting.interactionCard_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:01.91457+00:00
-- url     : https://prove2.me/theorems/f6188a96-311b-5c79-b4d1-4a17036492ab
-- title:
--   Setting: interaction Card tendsto
-- statement:
--   The number of q-body interactions diverges along the system-size family.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaosAsymptotic.lean#L104-L117
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaosAsymptotic.lean#L104-L117

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open Filter Asymptotics
open scoped Topology
open SYK SYK.CLT

theorem SYK.CLT.Setting.interactionCard_tendsto {q : ℕ} (S : Setting q) :
    Tendsto (fun n => Fintype.card (InteractionIndex (S.N n) q)) atTop atTop := by sorry
