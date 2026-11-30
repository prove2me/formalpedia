-- Prove2me | Theorems.hex_fd.hex_35.Thm_GlobalTheory_HCF_ModGrowth_norm_ringEquivComplex
-- name    : GlobalTheory.HCF.ModGrowth.norm_ringEquivComplex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:14.954145+00:00
-- url     : https://prove2.me/theorems/fd352b95-35b0-5dea-8735-e196593c31bd
-- title:
--   Mod Growth: norm ring Equiv Complex
-- statement:
--   The Mod Growth construction uses the norm ring Equiv Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateGrowthSpanHarishChandraFiniteForms.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateGrowthSpanHarishChandraFiniteForms.lean#L16-L19

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_fc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateGrowthSpanHarishChandraFiniteForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.ModGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.HCF.ModGrowth.norm_ringEquivComplex (w : InfinitePlace E) (hw : w.IsComplex) (x : w.Completion) :
    ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex hw x‖ = ‖x‖ := by sorry
