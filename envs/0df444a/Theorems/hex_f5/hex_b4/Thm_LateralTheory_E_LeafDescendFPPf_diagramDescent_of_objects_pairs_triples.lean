-- Prove2me | Theorems.hex_f5.hex_b4.Thm_LateralTheory_E_LeafDescendFPPf_diagramDescent_of_objects_pairs_triples
-- name    : LateralTheory.E.LeafDescendFPPf.diagramDescent_of_objects_pairs_triples
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:33.095277+00:00
-- url     : https://prove2.me/theorems/f5b40f23-6c72-5663-ac3d-ca846389beb4
-- title:
--   Leaf Descend FPPf: diagram Descent of objects pairs triples
-- statement:
--   The Leaf Descend FPPf construction uses the diagram Descent of objects pairs triples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendFPPf.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendFPPf.lean#L36-L41

import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescendFPPf

theorem LateralTheory.E.LeafDescendFPPf.diagramDescent_of_objects_pairs_triples (hO : LeafObjFP) (hP : LeafPairFP) (hT : LeafTripleFP) : LeafDescendFP := by sorry
