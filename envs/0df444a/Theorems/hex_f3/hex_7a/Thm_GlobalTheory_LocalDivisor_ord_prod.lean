-- Prove2me | Theorems.hex_f3.hex_7a.Thm_GlobalTheory_LocalDivisor_ord_prod
-- name    : GlobalTheory.LocalDivisor.ord_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:16.745185+00:00
-- url     : https://prove2.me/theorems/f37af657-1983-4652-ac19-37db066be5a4
-- title:
--   Local Divisor: ord prod
-- statement:
--   The Local Divisor construction uses the ord prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L101-L109

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LocalDivisor.ord_prod (P : HeightOneSpectrum (𝓞 E)) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : ord P (∏ i ∈ s, g i) = ∑ i ∈ s, ord P (g i) := by sorry
