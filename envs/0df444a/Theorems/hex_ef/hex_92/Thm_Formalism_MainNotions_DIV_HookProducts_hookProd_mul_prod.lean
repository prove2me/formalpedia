-- Prove2me | Theorems.hex_ef.hex_92.Thm_Formalism_MainNotions_DIV_HookProducts_hookProd_mul_prod
-- name    : Formalism.MainNotions.DIV.HookProducts.hookProd_mul_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:05:29.784697+00:00
-- url     : https://prove2.me/theorems/ef929de8-8079-5ff9-84ee-d75d95e182f8
-- title:
--   Hook Products: hook Prod mul prod
-- statement:
--   The Hook Products construction uses the hook Prod mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L180-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L180-L194

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open HookLengthProduct

theorem Formalism.MainNotions.DIV.HookProducts.hookProd_mul_prod (n : ℕ) (a : ℕ → ℕ) (h1 : ∀ i < n, 1 ≤ a i)
    (hmono : ∀ i l, i < l → l < n → a l ≤ a i) :
    Formalism.LatticeIndexTer.hookProd (YoungDiagram.ofRowLens (((List.range n).map a).insertionSort (· ≥ ·))
              List.sortedGE_insertionSort) *
              (∏ i ∈ Finset.range n, ∏ l ∈ Finset.Ioo i n, (a i + l - a l - i)) =
      ∏ i ∈ Finset.range n, (a i + n - 1 - i).factorial := by sorry
