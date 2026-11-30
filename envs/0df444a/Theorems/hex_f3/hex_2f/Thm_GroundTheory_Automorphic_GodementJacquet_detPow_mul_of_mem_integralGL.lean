-- Prove2me | Theorems.hex_f3.hex_2f.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul_of_mem_integralGL
-- name    : GroundTheory.Automorphic.GodementJacquet.detPow_mul_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:00.688477+00:00
-- url     : https://prove2.me/theorems/f32f477d-b78f-5441-88d4-2606f96f0071
-- title:
--   Godement Jacquet: det Pow mul of mem integral GL
-- statement:
--   The Godement Jacquet construction uses the det Pow mul of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L49-L58

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.detPow_mul_of_mem_integralGL (g : GL (Fin n) F) {y : GL (Fin n) F}
    (hy : y ∈ integralGL F n) (s : ℂ) : detPow (g * y) s = detPow g s := by sorry
