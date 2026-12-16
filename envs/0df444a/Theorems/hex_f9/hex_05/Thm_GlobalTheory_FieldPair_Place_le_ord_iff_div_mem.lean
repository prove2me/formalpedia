-- Prove2me | Theorems.hex_f9.hex_05.Thm_GlobalTheory_FieldPair_Place_le_ord_iff_div_mem
-- name    : GlobalTheory.FieldPair.Place.le_ord_iff_div_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:06.349175+00:00
-- url     : https://prove2.me/theorems/f9059cd7-24e9-535a-a6be-bbce0c696cf7
-- title:
--   Place: le ord iff div mem
-- statement:
--   The Place construction uses the le ord iff div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceWeightedOverPlace.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceWeightedOverPlace.lean#L103-L107

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_e8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightedMonomialValuationOfParametersStatement
import Definitions.hex_bf.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularLocalModelGraphOfPlaceStatement
import Definitions.hex_4f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceWeightedOverPlace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.Place.le_ord_iff_div_mem {k K : Type} [Field k] [Field K] {c : k →+* K} (V : Place c)
    {f t : K} (hf : f ≠ 0) (ht : t ≠ 0) : V.ord t ≤ V.ord f ↔ f / t ∈ V.ring := by sorry
