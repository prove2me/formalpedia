-- Prove2me | Theorems.hex_ee.hex_e4.Thm_P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
-- name    : P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:09.353718+00:00
-- url     : https://prove2.me/theorems/eee4312c-2b7e-58b0-b439-caa88ccc763b
-- title:
--   P2 M Lateral Theory E Over MVPf kk fst  814f5818d7f9: P2 M Lateral Theory E Over MVPf kk fst  814f5818d7f9
-- statement:
--   The P2 M Lateral Theory E Over MVPf kk fst  814f5818d7f9 construction uses the P2 M Lateral Theory E Over MVPf kk fst  814f5818d7f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L75-L76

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

theorem P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9 (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ pullback.fst p (V ⊓ W).ι = pullback.fst _ _ ≫ pullback.fst p V.ι := by sorry

alias «LateralTheory».«E».«OverMVPf».«kk_fst'» := P2M_LateralTheory_E_OverMVPf_kk_fst__814f5818d7f9
