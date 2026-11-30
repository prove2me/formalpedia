-- Prove2me | Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:59:58.767831+00:00
-- url     : https://prove2.me/theorems/efd3966f-e7af-45bb-b163-5d80d679ee07
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker is Sm d  322bde858a82: P2 M Ground Theory Automorphic Arch Whittaker is Sm d  322bde858a82
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker is Sm d  322bde858a82 construction uses the P2 M Ground Theory Automorphic Arch Whittaker is Sm d  322bde858a82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L24-L25

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82 {v : H} (hv : IsSm σ v) (X : gl2) : IsSm σ (dπ σ X v) := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«isSm_dπ» := P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
