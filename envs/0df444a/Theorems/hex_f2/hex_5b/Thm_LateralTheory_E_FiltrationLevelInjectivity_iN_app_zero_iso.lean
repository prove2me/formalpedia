-- Prove2me | Theorems.hex_f2.hex_5b.Thm_LateralTheory_E_FiltrationLevelInjectivity_iN_app_zero_iso
-- name    : LateralTheory.E.FiltrationLevelInjectivity.iN_app_zero_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:35:59.455544+00:00
-- url     : https://prove2.me/theorems/f25b6678-b01c-5a59-b6b0-ecb738255586
-- title:
--   Filtration Level Injectivity: i N app zero iso
-- statement:
--   The Filtration Level Injectivity construction uses the i N app zero iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelInjectivity.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelInjectivity.lean#L31-L41

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelInjectivity

theorem LateralTheory.E.FiltrationLevelInjectivity.iN_app_zero_iso {Y X : Scheme.{0}} (f : Y ⟶ X) : IsIso ((iN f).app (op ⦋0⦌)) := by sorry
