-- Prove2me | Theorems.hex_db.hex_62.Thm_GroundTheory_PAdicHodge_APFData_relNorm_eq_prod
-- name    : GroundTheory.PAdicHodge.APFData.relNorm_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:53.614757+00:00
-- url     : https://prove2.me/theorems/db620faf-7097-5c3b-b789-d37fe62cd8cb
-- title:
--   APFData: rel Norm eq prod
-- statement:
--   The APFData construction uses the rel Norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L266-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L266-L269

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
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
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
open GroundTheory.PAdicHodge.APFData
variable (d : APFData L)

theorem GroundTheory.PAdicHodge.APFData.relNorm_eq_prod (n : ℕ) {y : Ω} (hy : y ∈ (d.F (n + 1) : IntermediateField K Ω)) :
    relNorm (d.F_le n) y = ∏ σ ∈ d.T n, σ y := by sorry
