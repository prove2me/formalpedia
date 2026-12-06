-- Prove2me | Theorems.hex_f2.hex_8b.Thm_P2M_GlobalTheory_CayleyBlock_dList_append__11eb0fe8a5cb
-- name    : P2M_GlobalTheory_CayleyBlock_dList_append__11eb0fe8a5cb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:06.616017+00:00
-- url     : https://prove2.me/theorems/f28b8a44-60b8-54f5-b0ba-8fa9193f3ecc
-- title:
--   P2 M Global Theory Cayley Block d List append  11eb0fe8a5cb: P2 M Global Theory Cayley Block d List append  11eb0fe8a5cb
-- statement:
--   The P2 M Global Theory Cayley Block d List append  11eb0fe8a5cb construction uses the P2 M Global Theory Cayley Block d List append  11eb0fe8a5cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L12-L14

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyOperatorPowEqSignedSumPartialDerivs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
set_option autoImplicit false
open GlobalTheory GlobalTheory.CayleyBlock

theorem P2M_GlobalTheory_CayleyBlock_dList_append__11eb0fe8a5cb {σ : Type} [DecidableEq σ] (l₁ l₂ : List σ) :
    dList (l₁ ++ l₂) = dList l₁ * dList l₂ := by sorry

alias «GlobalTheory».«CayleyBlock».«dList_append'» := P2M_GlobalTheory_CayleyBlock_dList_append__11eb0fe8a5cb
