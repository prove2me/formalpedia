-- Prove2me | Theorems.hex_e3.hex_d0.Thm_LateralTheory_E_StalkGermPf_res_res
-- name    : LateralTheory.E.StalkGermPf.res_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:07.300183+00:00
-- url     : https://prove2.me/theorems/e3d046ef-01ba-57b3-9268-f0e8177fd5b6
-- title:
--   Stalk Germ Pf: res res
-- statement:
--   The Stalk Germ Pf construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L42-L45

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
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
open LateralTheory LateralTheory.E LateralTheory.E.StalkGermPf
variable {Y X S : Scheme.{0}}

theorem LateralTheory.E.StalkGermPf.res_res (p : X ⟶ S) {W V U : S.Opens} (h1 : W ≤ V) (h2 : V ≤ U) :
    resO p h1 ≫ resO p h2 = resO p (h1.trans h2) := by sorry
