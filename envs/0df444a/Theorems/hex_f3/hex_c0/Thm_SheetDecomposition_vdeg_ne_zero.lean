-- Prove2me | Theorems.hex_f3.hex_c0.Thm_SheetDecomposition_vdeg_ne_zero
-- name    : SheetDecomposition.vdeg_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:19:00.122132+00:00
-- url     : https://prove2.me/theorems/f3c0379e-2669-5d24-86f6-4a70155c54ee
-- title:
--   Sheet Decomposition: vdeg ne zero
-- statement:
--   The Sheet Decomposition construction uses the vdeg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L22-L24

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]

theorem SheetDecomposition.vdeg_ne_zero (O : ValuationSubring Ω) {y : (Σ b, ι b) → Ω} (h : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (a : K → ℤ) :
    vdeg O y a ≠ 0 := by sorry
