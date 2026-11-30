-- Prove2me | Theorems.hex_f0.hex_9d.Thm_LateralTheory_E_InjStepPf_fO_res
-- name    : LateralTheory.E.InjStepPf.fO_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:48.709193+00:00
-- url     : https://prove2.me/theorems/f09d851c-3482-5998-840d-0565f5e3e2ff
-- title:
--   Inj Step Pf: f O res
-- statement:
--   The Inj Step Pf construction uses the f O res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/InjStepPf.lean#L45-L48

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.InjStepPf
variable {X S : Scheme.{0}}

theorem LateralTheory.E.InjStepPf.fO_res {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    resO (f ≫ p) h ≫ fO f p U = fO f p V ≫ resO p h := by sorry
