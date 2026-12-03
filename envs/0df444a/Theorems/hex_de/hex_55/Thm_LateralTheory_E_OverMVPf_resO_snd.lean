-- Prove2me | Theorems.hex_de.hex_55.Thm_LateralTheory_E_OverMVPf_resO_snd
-- name    : LateralTheory.E.OverMVPf.resO_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:01.485264+00:00
-- url     : https://prove2.me/theorems/de55d417-fba7-56e0-bad4-ac9447c47cbf
-- title:
--   Over MVPf: res O snd
-- statement:
--   The Over MVPf construction uses the res O snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L16-L18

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

theorem LateralTheory.E.OverMVPf.resO_snd (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    resO p h ≫ pullback.snd p U.ι ≫ U.ι = pullback.snd p V.ι ≫ V.ι := by sorry
