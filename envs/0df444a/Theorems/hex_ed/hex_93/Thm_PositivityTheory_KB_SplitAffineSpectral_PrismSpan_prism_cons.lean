-- Prove2me | Theorems.hex_ed.hex_93.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_cons
-- name    : PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:59:47.989204+00:00
-- url     : https://prove2.me/theorems/ed93e247-505f-5b48-a494-30710ce9b4f6
-- title:
--   Prism Span: prism cons
-- statement:
--   The Prism Span construction uses the prism cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L26-L30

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

theorem PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_cons (φ : Y → Y) {n : ℕ} (F : (Fin (n + 2) → Y) → ℝ) (a : Y) (w : Fin n → Y) :
    prism φ F (Fin.cons a w) = F (Fin.cons a (Fin.cons (φ a) (fun i => φ (w i)))) -
      prism φ (fun w' => F (Fin.cons a w')) w := by sorry
