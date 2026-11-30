-- Prove2me | Theorems.hex_fd.hex_4a.Thm_P2M_GroundTheory_Automorphic_ArchWhittakerC_isSmC_d_C_a343e344bb92
-- name    : P2M_GroundTheory_Automorphic_ArchWhittakerC_isSmC_d_C_a343e344bb92
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:21:02.609673+00:00
-- url     : https://prove2.me/theorems/fd4a5a10-ef03-57ec-ba43-1288b66e1953
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker C is Sm C d C a343e344bb92: P2 M Ground Theory Automorphic Arch Whittaker C is Sm C d C a343e344bb92
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker C is Sm C d C a343e344bb92 construction uses the P2 M Ground Theory Automorphic Arch Whittaker C is Sm C d C a343e344bb92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsSmCCre.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsSmCCre.lean#L18-L19

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_17.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix Complex
open scoped Matrix.Norms.L2Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)

theorem P2M_GroundTheory_Automorphic_ArchWhittakerC_isSmC_d_C_a343e344bb92 {v : H} (hv : IsSmC σ v) (X : gl2C) : IsSmC σ (dπC σ X v) := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittakerC».«isSmC_dπC» := P2M_GroundTheory_Automorphic_ArchWhittakerC_isSmC_d_C_a343e344bb92
