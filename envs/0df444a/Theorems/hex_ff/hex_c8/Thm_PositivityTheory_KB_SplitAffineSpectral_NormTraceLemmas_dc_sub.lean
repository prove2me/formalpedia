-- Prove2me | Theorems.hex_ff.hex_c8.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_dc_sub
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.dc_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:55:32.695511+00:00
-- url     : https://prove2.me/theorems/ffc8ec2a-0773-5674-8d8a-0ab89bfa8358
-- title:
--   Norm Trace Lemmas: dc sub
-- statement:
--   The Norm Trace Lemmas construction uses the dc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SuccAboveEqFc.lean#L34-L35

import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_2b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SuccAboveEqFc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
variable {Y : Type}

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.dc_sub {m : ℕ} (F G : (Fin (m + 1) → Y) → ℝ) : dc (F - G) = dc F - dc G := by sorry
