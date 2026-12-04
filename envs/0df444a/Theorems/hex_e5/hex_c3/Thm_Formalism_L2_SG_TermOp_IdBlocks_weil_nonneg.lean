-- Prove2me | Theorems.hex_e5.hex_c3.Thm_Formalism_L2_SG_TermOp_IdBlocks_weil_nonneg
-- name    : Formalism.L2.SG.TermOp.IdBlocks.weil_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:58.208824+00:00
-- url     : https://prove2.me/theorems/e5c338fe-6959-5e84-992e-e7111fd85d6c
-- title:
--   Id Blocks: weil nonneg
-- statement:
--   The Id Blocks construction uses the weil nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L374-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L374-L405

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem Formalism.L2.SG.TermOp.IdBlocks.weil_nonneg (μG μS ν : Measure G) [SFinite μS]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂μS) ∂ν)
    (f : G → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μG) :
    (∀ᵐ x ∂ν, Integrable (fun s => f (s * x)) μS) ∧ Integrable (fun x => ∫ s, f (s * x) ∂μS) ν ∧
      ∫ x, f x ∂μG = ∫ x, ∫ s, f (s * x) ∂μS ∂ν := by sorry
