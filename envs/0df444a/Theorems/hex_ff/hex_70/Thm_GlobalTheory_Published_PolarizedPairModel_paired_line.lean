-- Prove2me | Theorems.hex_ff.hex_70.Thm_GlobalTheory_Published_PolarizedPairModel_paired_line
-- name    : GlobalTheory.Published.PolarizedPairModel.paired_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:48:05.597482+00:00
-- url     : https://prove2.me/theorems/ff704cf1-b64c-5632-8ecb-3a712811ef75
-- title:
--   Polarized Pair Model: paired line
-- statement:
--   The Polarized Pair Model construction uses the paired line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L38-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L38-L91

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.Published.PolarizedPairModel.paired_line (μ ξ : HChar L) : Paired (line μ) (line ξ) conjOp ↔
    ∀ o : Op L 1, opMul μ o * opMul ξ (conjOp o) = 1 ∧ opAdd μ o + opAdd ξ (conjOp o) = 0 := by sorry
