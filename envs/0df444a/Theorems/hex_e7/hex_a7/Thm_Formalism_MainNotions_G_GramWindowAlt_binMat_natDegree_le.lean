-- Prove2me | Theorems.hex_e7.hex_a7.Thm_Formalism_MainNotions_G_GramWindowAlt_binMat_natDegree_le
-- name    : Formalism.MainNotions.G.GramWindowAlt.binMat_natDegree_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:18.158831+00:00
-- url     : https://prove2.me/theorems/e7a78d59-10e0-5f6f-9127-b4c4ec3f1b6f
-- title:
--   Gram Window Alt: bin Mat nat Degree le
-- statement:
--   The Gram Window Alt construction uses the bin Mat nat Degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L24-L30

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Polynomial Finset Formalism.GM
variable (K : Type) [Field K] [CharZero K]

theorem Formalism.MainNotions.G.GramWindowAlt.binMat_natDegree_le {n : ℕ} (J : ℕ) (c : Fin n → Fin n → ℕ → K) (a b : Fin n) :
    (binMatK K J c a b).natDegree ≤ J := by sorry
