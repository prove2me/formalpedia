-- Prove2me | Theorems.hex_e5.hex_69.Thm_Formalism_MainNotions_LocalTheoryWindows_tyA_thick
-- name    : Formalism.MainNotions.LocalTheoryWindows.tyA_thick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:12:09.69572+00:00
-- url     : https://prove2.me/theorems/e569dcf3-e355-51e4-aa84-bdcc5b3c6d43
-- title:
--   Local Theory Windows: ty A thick
-- statement:
--   The Local Theory Windows construction uses the ty A thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcIffLocalOfAdmissible.lean#L323-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcIffLocalOfAdmissible.lean#L323-L328

import Mathlib
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_98.hex_e7.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColTwoStep
import Definitions.hex_d2.hex_68.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ArcExp
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalTheoryWindows
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module

theorem Formalism.MainNotions.LocalTheoryWindows.tyA_thick {n : ℕ} (b η : ℕ) (up : ZMod n → Bool) (size : ZMod n → ℕ) (i : ZMod n) :
    (tyA b η up size i).thick = true ↔ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i := by sorry
