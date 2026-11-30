-- Prove2me | Theorems.hex_fa.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_up_surj_a97217a79961
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_up_surj_a97217a79961
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:08:06.42831+00:00
-- url     : https://prove2.me/theorems/fadf36fc-286c-464b-b863-fa8368706a51
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cech Double Stair Dbl Data up surj a97217a79961: P2 M Ground Theory Heights  Heights Kleiman Cech Double Stair Dbl Data up surj a97217a79961
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cech Double Stair Dbl Data up surj a97217a79961 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cech Double Stair Dbl Data up surj a97217a79961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCechDoubleStair.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCechDoubleStair.lean#L73-L76

import Mathlib
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDoubleStair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.CechDouble
universe u v
open GroundTheory.Heights₂.Heights.Kleiman.CechDouble.Stair
attribute [instance] DblData.gD DblData.mD DblData.gA DblData.mA DblData.gC DblData.mC
variable {R : Type u} [CommRing R]
open GroundTheory.Heights₂.Heights.Kleiman.CechDouble.Stair.DblData

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_up_surj_a97217a79961 (X : DblData R) (n : ℕ) (w : X.shift.C n) : ∃ z, X.up n z = w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CechDouble».«Stair».«DblData».«up_surj» := P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_up_surj_a97217a79961
