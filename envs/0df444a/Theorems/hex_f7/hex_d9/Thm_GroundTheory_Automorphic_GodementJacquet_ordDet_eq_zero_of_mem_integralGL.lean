-- Prove2me | Theorems.hex_f7.hex_d9.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_eq_zero_of_mem_integralGL
-- name    : GroundTheory.Automorphic.GodementJacquet.ordDet_eq_zero_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:30.693799+00:00
-- url     : https://prove2.me/theorems/f7d9d5f4-a80c-550e-931b-6217cb2efdfe
-- title:
--   Godement Jacquet: ord Det eq zero of mem integral GL
-- statement:
--   The Godement Jacquet construction uses the ord Det eq zero of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L39-L47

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

theorem GroundTheory.Automorphic.GodementJacquet.ordDet_eq_zero_of_mem_integralGL {y : GL (Fin n) F} (hy : y ∈ integralGL F n) : ordDet y = 0 := by sorry
