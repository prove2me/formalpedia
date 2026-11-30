-- Prove2me | Theorems.hex_ed.hex_28.Thm_LateralTheory_E_DiagramDescent_fp_snd
-- name    : LateralTheory.E.DiagramDescent.fp_snd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:13:23.904836+00:00
-- url     : https://prove2.me/theorems/ed287aad-9cdd-545b-9d79-111247e1b389
-- title:
--   Diagram Descent: fp snd
-- statement:
--   The Diagram Descent construction uses the fp snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramDescent.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramDescent.lean#L23-L25

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_45.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendMapPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Definitions.hex_94.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_DiagramDescent
import Theorems.hex_7f.hex_9a.Thm_LateralTheory_E_LeafObjGluePf_fp_snd
import Theorems.hex_43.hex_71.Thm_LateralTheory_E_LeafPairFPPf_fp_snd
import Theorems.hex_83.hex_e9.Thm_LateralTheory_E_LeafTripleFPPf_fp_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.DiagramDescent

theorem LateralTheory.E.DiagramDescent.fp_snd {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : FP f) : FP (pullback.snd f g) := by sorry
