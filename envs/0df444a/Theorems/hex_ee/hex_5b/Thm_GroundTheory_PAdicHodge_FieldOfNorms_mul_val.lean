-- Prove2me | Theorems.hex_ee.hex_5b.Thm_GroundTheory_PAdicHodge_FieldOfNorms_mul_val
-- name    : GroundTheory.PAdicHodge.FieldOfNorms.mul_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:06.361708+00:00
-- url     : https://prove2.me/theorems/ee5bdca9-9af8-5093-b7de-3026097dbaab
-- title:
--   Field Of Norms: mul val
-- statement:
--   The Field Of Norms construction uses the mul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNorms.lean#L66-L71

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
import Theorems.hex_a0.hex_56.Thm_GroundTheory_PAdicHodge_NormTower_Fam_mul_val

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
open GroundTheory.PAdicHodge.FieldOfNorms

theorem GroundTheory.PAdicHodge.FieldOfNorms.mul_val (x y : FieldOfNorms K Ω L) (E : FinSub K Ω L) : (x * y).1 E = x.1 E * y.1 E := by sorry
