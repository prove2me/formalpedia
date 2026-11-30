-- Prove2me | Theorems.hex_f4.hex_b6.Thm_LateralTheory_E_LeafTensUPPf_etale_tensor_pairing_universal_property_holds
-- name    : LateralTheory.E.LeafTensUPPf.etale_tensor_pairing_universal_property_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:50.82626+00:00
-- url     : https://prove2.me/theorems/f4b69f37-b01d-5893-a6c7-54529c5a95c4
-- title:
--   Leaf Tens UPPf: etale tensor pairing universal property holds
-- statement:
--   The Leaf Tens UPPf construction uses the etale tensor pairing universal property holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L68-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L68-L87

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_21.hex_27.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensUPPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensUPPf
open LateralTheory.E.LeafTwTensExPf
open Classical
variable {R : Type} [CommRing R] {I J K : Cx R}

theorem LateralTheory.E.LeafTensUPPf.etale_tensor_pairing_universal_property_holds : LateralTheory.E.LeafPairExtPf2.LeafTensUP := by sorry
