-- Prove2me | Theorems.hex_f3.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_Pol
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finrank_Pol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:32.986692+00:00
-- url     : https://prove2.me/theorems/f37651b0-b068-4462-a199-650d53bc216e
-- title:
--   Pf: finrank Pol
-- statement:
--   The Pf construction uses the finrank Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L33-L39

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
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

theorem Formalism.MainNotions.ColumnSystems.Pf.finrank_Pol (K : Type*) [Field K] (N r : ℕ) (hr : 0 < r) (d : Fin N → ℕ) :
    Module.finrank K (Pol K r d) = ∏ i, sdXi r (d i) := by sorry
