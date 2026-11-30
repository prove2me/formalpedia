-- Prove2me | Theorems.hex_f9.hex_14.Thm_LateralTheory_E_ZarIndPf_pull_bij_of_iso
-- name    : LateralTheory.E.ZarIndPf.pull_bij_of_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:30.288674+00:00
-- url     : https://prove2.me/theorems/f914d0fb-a557-5256-8dd7-7de4aca604e0
-- title:
--   Zar Ind Pf: pull bij of iso
-- statement:
--   The Zar Ind Pf construction uses the pull bij of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L34-L38

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.ZarIndPf

theorem LateralTheory.E.ZarIndPf.pull_bij_of_iso {E E' : Spc} (g : E ⟶ E') [IsIso g] {q' : ℕ} (F : Shv (ZMod q')) (n : ℤ) :
    Function.Bijective (pull _ g F n) := by sorry
