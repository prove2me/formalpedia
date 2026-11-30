-- Prove2me | Theorems.hex_e0.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_lev_deg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.lev_deg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:16:37.782972+00:00
-- url     : https://prove2.me/theorems/e09a0d2e-4ffa-5cf0-add9-d62cd95ef20c
-- title:
--   Pf: lev deg
-- statement:
--   The Pf construction uses the lev deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L48-L60

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.lev_deg (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (a : Fin (2 * s + 1)) :
    ((blockData p S aTop aPlus m b).lettersAt jl jp).deg a =
      (segChain p S aTop b).deg a - jE S jl (a.val / 2) - (if a.val = 2 * s then jp else 0) := by sorry
