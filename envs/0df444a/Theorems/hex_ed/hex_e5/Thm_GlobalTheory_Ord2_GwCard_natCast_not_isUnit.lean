-- Prove2me | Theorems.hex_ed.hex_e5.Thm_GlobalTheory_Ord2_GwCard_natCast_not_isUnit
-- name    : GlobalTheory.Ord2.GwCard.natCast_not_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:57:25.289301+00:00
-- url     : https://prove2.me/theorems/ede58844-f2ad-5329-b67f-e5d495f6687b
-- title:
--   Gw Card: nat Cast not is Unit
-- statement:
--   The Gw Card construction uses the nat Cast not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBounded.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBounded.lean#L14-L29

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_8d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzero
import Definitions.hex_c8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGaloisInvariantsOrdinaryRankTwoModPowBounded
import Theorems.hex_0c.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_natCast_not_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwCard
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.GwCard.natCast_not_isUnit (c : Coef l) : ¬ IsUnit ((l : ℕ) : c.O) := by sorry
