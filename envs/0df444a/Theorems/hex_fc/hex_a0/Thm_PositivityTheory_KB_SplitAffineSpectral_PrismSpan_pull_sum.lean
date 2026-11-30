-- Prove2me | Theorems.hex_fc.hex_a0.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_pull_sum
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.pull_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:07.214678+00:00
-- url     : https://prove2.me/theorems/fca0e988-3872-5ce0-9c87-60974131f043
-- title:
--   Prism Span: pull sum
-- statement:
--   The Prism Span construction uses the pull sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanStep.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanStep.lean#L22-L30

import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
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
variable {G P : Type} [Group G] [Group P]

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.pull_sum (ρ : P →* G) {n k : ℕ} (a : Fin k → ℝ) (α : Fin k → Fin n → (Additive G →+ ℝ)) :
    (fun z : Fin (n + 1) → P => (∑ i, a i • cupH (α i)) (fun j => ρ (z j))) =
      ∑ i, a i • cupH (fun j => (α i j).comp (MonoidHom.toAdditive ρ)) := by sorry
