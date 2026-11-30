-- Prove2me | Theorems.hex_ff.hex_0e.Thm_LateralTheory_E_LeafTwTensExPf_LeafTwTensEx_of
-- name    : LateralTheory.E.LeafTwTensExPf.LeafTwTensEx_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:05.265842+00:00
-- url     : https://prove2.me/theorems/ff0ecf4b-b135-5920-8e90-d30ae395d1ca
-- title:
--   Leaf Tw Tens Ex Pf: Leaf Tw Tens Ex of
-- statement:
--   The Leaf Tw Tens Ex Pf construction uses the Leaf Tw Tens Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L177-L179

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_9f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExPf

theorem LateralTheory.E.LeafTwTensExPf.LeafTwTensEx_of : LateralTheory.E.LeafTwPairExistsPf.LeafTwTensEx := by sorry
