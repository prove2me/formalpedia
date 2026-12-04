-- Prove2me | Theorems.hex_f4.hex_ab.Thm_GroundTheory_PAdicHodge_IsStrictlyAPF_nonempty_apfData
-- name    : GroundTheory.PAdicHodge.IsStrictlyAPF.nonempty_apfData
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:44:00.914772+00:00
-- url     : https://prove2.me/theorems/f4ab7094-40d8-5a13-94f5-2e11dcfef3d6
-- title:
--   Is Strictly APF: nonempty apf Data
-- statement:
--   The Is Strictly APF construction uses the nonempty apf Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsAPF.lean#L159-L162

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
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
variable {L : IntermediateField K Ω} [IsGalois K L]

theorem GroundTheory.PAdicHodge.IsStrictlyAPF.nonempty_apfData (h : IsStrictlyAPF K Ω L) : Nonempty (APFData L) := by sorry
