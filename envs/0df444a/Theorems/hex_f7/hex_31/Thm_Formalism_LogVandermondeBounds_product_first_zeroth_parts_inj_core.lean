-- Prove2me | Theorems.hex_f7.hex_31.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_inj_core
-- name    : Formalism.LogVandermondeBounds.product_first_zeroth_parts.inj_core
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:16:40.00014+00:00
-- url     : https://prove2.me/theorems/f73168e3-b0b5-4fc0-8b27-6a53673624d3
-- title:
--   product first zeroth parts: inj core
-- statement:
--   The product first zeroth parts construction uses the inj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/MulSingleMulApplySelf.lean#L71-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogVandermondeBounds/LogVandermondeProofs/MulSingleMulApplySelf.lean#L71-L105

import Definitions.hex_f2.hex_43.Def_Formalism_LogVandermondeBounds_FinrankFiberSumZero
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LogVandermondeBounds Formalism.LogVandermondeBounds.product_first_zeroth_parts
open Finset
variable {ι H K : Type} [Fintype ι] [DecidableEq ι] [Group H] [Fintype H] [DecidableEq H] [Field K]

theorem Formalism.LogVandermondeBounds.product_first_zeroth_parts.inj_core (ψ : (ι → H) → K)
    (hψ : ∀ (v : ι) (h : ι → H), ∑ c : H, ψ ((Pi.mulSingle v c : ι → H) * h) = 0)
    (h0 : ∀ a : ι → {c : H // c ≠ 1}, ψ (fun w => (a w : H)) = 0) :
    ∀ h, ψ h = 0 := by sorry
