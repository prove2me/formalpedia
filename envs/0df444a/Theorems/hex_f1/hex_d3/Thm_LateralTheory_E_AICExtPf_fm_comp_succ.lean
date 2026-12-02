-- Prove2me | Theorems.hex_f1.hex_d3.Thm_LateralTheory_E_AICExtPf_fm_comp_succ
-- name    : LateralTheory.E.AICExtPf.fm_comp_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:23.818817+00:00
-- url     : https://prove2.me/theorems/f1d3e683-4fb3-50fc-93aa-40f3322e95d2
-- title:
--   AICExt Pf: fm comp succ
-- statement:
--   The AICExt Pf construction uses the fm comp succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension.lean#L36-L41

import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bd.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf

theorem LateralTheory.E.AICExtPf.fm_comp_succ (C : CommRingCat.{0}) (i j : ℕ) (h : i ≤ j) (h' : i ≤ j + 1) :
    fm C i (j + 1) h' = (stepHom (towerObj C j)).comp (fm C i j h) := by sorry
