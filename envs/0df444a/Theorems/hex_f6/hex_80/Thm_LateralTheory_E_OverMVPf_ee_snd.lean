-- Prove2me | Theorems.hex_f6.hex_80.Thm_LateralTheory_E_OverMVPf_ee_snd
-- name    : LateralTheory.E.OverMVPf.ee_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:02.600723+00:00
-- url     : https://prove2.me/theorems/f6805e7b-0dda-5d5b-92b8-d66740d592e2
-- title:
--   Over MVPf: ee snd
-- statement:
--   The Over MVPf construction uses the ee snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L105-L106

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}

theorem LateralTheory.E.OverMVPf.ee_snd (p : X ⟶ S) (V W : S.Opens) : ee p V W ≫ pullback.snd _ _ = resO p (inf_le_right : V ⊓ W ≤ W) := by sorry
