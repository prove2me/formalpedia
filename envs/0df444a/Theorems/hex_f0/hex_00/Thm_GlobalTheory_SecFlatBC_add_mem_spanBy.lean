-- Prove2me | Theorems.hex_f0.hex_00.Thm_GlobalTheory_SecFlatBC_add_mem_spanBy
-- name    : GlobalTheory.SecFlatBC.add_mem_spanBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:30:28.815593+00:00
-- url     : https://prove2.me/theorems/f000d70d-2a69-51c9-bbad-fd00b0f4f60d
-- title:
--   Sec Flat BC: add mem span By
-- statement:
--   The Sec Flat BC construction uses the add mem span By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierSectionsFlatBaseChangeLinearlyDisjoint.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierSectionsFlatBaseChangeLinearlyDisjoint.lean#L24-L32

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsEmbedFunctionFieldRegularStatement
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFractionInjectiveOfTensorInjectiveStatement
import Definitions.hex_12.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanIInterSubmodulesOfFlatBaseChangeStatement
import Definitions.hex_6b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointOfFlatBaseChangeEmbedsStatement
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SecFlatBC
variable {R₁ F₁ : Type} [CommRing R₁] [CommRing F₁]

theorem GlobalTheory.SecFlatBC.add_mem_spanBy (c : R₁ →+* F₁) (T : Set F₁) {a b : F₁} (ha : a ∈ spanBy c T) (hb : b ∈ spanBy c T) :
    a + b ∈ spanBy c T := by sorry
