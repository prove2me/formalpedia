-- Prove2me | Theorems.hex_f1.hex_b6.Thm_Formalism_MainNotions_G_Inhab_exists_admissible_setting
-- name    : Formalism.MainNotions.G.Inhab.exists_admissible_setting
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:14.573312+00:00
-- url     : https://prove2.me/theorems/f1b61325-13f4-587e-9339-d40c1e2b331d
-- title:
--   Inhab: exists admissible setting
-- statement:
--   The Inhab construction uses the exists admissible setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExistsHypothesesNonempty.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExistsHypothesesNonempty.lean#L118-L132

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.G.Inhab.exists_admissible_setting (D : D7) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ G : GAtP p, 1 ≤ G.P.nV ∧ Nonempty G.comp ∧ Formalism.MainNotions.SelectionLemmas.admitted D G := by sorry
