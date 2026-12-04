-- Prove2me | Theorems.hex_ea.hex_b0.Thm_Formalism_MainNotions_Inhab_subset_supp_baseE
-- name    : Formalism.MainNotions.Inhab.subset_supp_baseE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:23:36.822111+00:00
-- url     : https://prove2.me/theorems/eab0c41b-37c3-53cb-a7be-2f105bde5163
-- title:
--   Inhab: subset supp base E
-- statement:
--   The Inhab construction uses the subset supp base E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmErr.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmErr.lean#L55-L57

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_93.hex_8f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmErr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
variable {D : D7} {sc : Scale} {aT bT : D.host.TT → ℤ} {η Cc Ct CGam : ℝ} {j0 : ℕ}
open Classical

theorem Formalism.MainNotions.Inhab.subset_supp_baseE (h : LedHyp D sc aT bT η Cc Ct CGam j0) (Nu : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V)
    (S1 : Finset D.what₂.places.Pl) (X : ErrX D) (K : G.Consts) (c : ErrC) : S1 ⊆ (baseE h Nu S1 X K c).supp := by sorry
