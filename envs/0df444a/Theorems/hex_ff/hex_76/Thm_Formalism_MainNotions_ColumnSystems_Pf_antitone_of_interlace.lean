-- Prove2me | Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_antitone_of_interlace
-- name    : Formalism.MainNotions.ColumnSystems.Pf.antitone_of_interlace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:17.231135+00:00
-- url     : https://prove2.me/theorems/ff7642b1-500f-59b3-82f6-478fa91ea4ee
-- title:
--   Pf: antitone of interlace
-- statement:
--   The Pf construction uses the antitone of interlace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/StWeyl.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/StWeyl.lean#L26-L35

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_0a.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_StWeyl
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.antitone_of_interlace {r : ℕ} {lamN : Fin (r + 1) → ℕ} (hl : Antitone lamN) (nu : Fin r → ℕ)
    (h : ∀ i : Fin r, lamN i.succ ≤ nu i ∧ nu i ≤ lamN i.castSucc) : Antitone nu := by sorry
