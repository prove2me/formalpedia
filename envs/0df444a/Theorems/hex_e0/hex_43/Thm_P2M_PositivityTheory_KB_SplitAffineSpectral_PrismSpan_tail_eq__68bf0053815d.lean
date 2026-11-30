-- Prove2me | Theorems.hex_e0.hex_43.Thm_P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tail_eq__68bf0053815d
-- name    : P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tail_eq__68bf0053815d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:00.035946+00:00
-- url     : https://prove2.me/theorems/e0430336-f98c-5885-9c92-ff9c89be63a3
-- title:
--   P2 M Positivity Theory KB Split Affine Spectral Prism Span tail eq  68bf0053815d: P2 M Positivity Theory KB Split Affine Spectral Prism Span tail eq  68bf0053815d
-- statement:
--   The P2 M Positivity Theory KB Split Affine Spectral Prism Span tail eq  68bf0053815d construction uses the P2 M Positivity Theory KB Split Affine Spectral Prism Span tail eq  68bf0053815d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanCup.lean#L57-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanCup.lean#L57-L57

import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Definitions.hex_4b.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanCup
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
variable {P : Type} [Group P]

theorem P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tail_eq__68bf0053815d {α : Type} {k : ℕ} (q : Fin (k + 1) → α) : Fin.tail q = fun i => q i.succ := by sorry

alias «PositivityTheory».«KB».«SplitAffineSpectral».«PrismSpan».«tail_eq'» := P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tail_eq__68bf0053815d
