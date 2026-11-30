-- Prove2me | Theorems.hex_f7.hex_c1.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_uniformizer_smul_val
-- name    : GroundTheory.LocalField.FormalGroup.lubinTate_uniformizer_smul_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:38.437166+00:00
-- url     : https://prove2.me/theorems/f7c12d53-0e40-422b-9b8d-82bcc6fa29b8
-- title:
--   Formal Group: lubin Tate uniformizer smul val
-- statement:
--   The Formal Group construction uses the lubin Tate uniformizer smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L583-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L583-L586

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π} {f g : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.lubinTate_uniformizer_smul_val (hf : IsLubinTateSeries π f)
    (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) :
    (π • x).val = psEval f fun _ => x.val := by sorry
