-- Prove2me | Theorems.hex_fc.hex_6e.Thm_GlobalTheory_BlockPoint_mid_X_of_ne
-- name    : GlobalTheory.BlockPoint.mid_X_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:25:18.773989+00:00
-- url     : https://prove2.me/theorems/fc6e8c49-62ab-55c1-a6e8-df231fbb86a2
-- title:
--   Block Point: mid X of ne
-- statement:
--   The Block Point construction uses the mid X of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L57-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L57-L57

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest
open GlobalTheory GlobalTheory.BlockPoint

theorem GlobalTheory.BlockPoint.mid_X_of_ne {κ : Type} {x y z : κ} (hx : z ≠ x) (hy : z ≠ y) : mid x y (X z) = X z := by sorry
