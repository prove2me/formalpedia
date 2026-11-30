-- Prove2me | Theorems.hex_ea.hex_90.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_eq_zero_of_head
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_eq_zero_of_head
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:04:47.97208+00:00
-- url     : https://prove2.me/theorems/ea906ff8-f2c2-5ba3-a2cd-59dee88339a8
-- title:
--   Prism Span: prism eq zero of head
-- statement:
--   The Prism Span construction uses the prism eq zero of head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L142-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L142-L149

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_eq_zero_of_head (φ : Y → Y) : ∀ {n : ℕ} (F : (Fin (n + 2) → Y) → ℝ) (y : Fin (n + 1) → Y),
    (∀ z : Fin (n + 2) → Y, z 0 = y 0 → F z = 0) → prism φ F y = 0
  := by sorry
