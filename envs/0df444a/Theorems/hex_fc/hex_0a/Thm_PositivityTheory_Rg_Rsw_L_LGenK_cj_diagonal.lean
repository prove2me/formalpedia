-- Prove2me | Theorems.hex_fc.hex_0a.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_diagonal
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_diagonal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:13.277262+00:00
-- url     : https://prove2.me/theorems/fc0adb4d-0f0a-4866-9ab0-ec7190ca533c
-- title:
--   LGen K: cj diagonal
-- statement:
--   The LGen K construction uses the cj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean#L106-L107

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)
omit [Fintype n]

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_diagonal (f : n → R) : cj s (diagonal f) = diagonal fun i => s (f i) := by sorry
