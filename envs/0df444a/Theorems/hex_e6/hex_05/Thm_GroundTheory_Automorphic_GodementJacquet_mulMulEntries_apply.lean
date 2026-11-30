-- Prove2me | Theorems.hex_e6.hex_05.Thm_GroundTheory_Automorphic_GodementJacquet_mulMulEntries_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.mulMulEntries_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:00.923745+00:00
-- url     : https://prove2.me/theorems/e605815a-91b1-5e4f-a856-cb9bc5e383e7
-- title:
--   Godement Jacquet: mul Mul Entries apply
-- statement:
--   The Godement Jacquet construction uses the mul Mul Entries apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L42-L44

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.mulMulEntries_apply (a b : GL (Fin n) F) (z : Fin n × Fin n → F) :
    mulMulEntries F n a b z = entries F n ((a : Matrix (Fin n) (Fin n) F) * (entries F n).symm z *
      (b : Matrix (Fin n) (Fin n) F)) := by sorry
