-- Prove2me | Theorems.hex_fb.hex_ad.Thm_GlobalTheory_Parabolic_leviProj_inclusion
-- name    : GlobalTheory.Parabolic.leviProj_inclusion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:12:57.316005+00:00
-- url     : https://prove2.me/theorems/fbadf153-0658-590e-95a6-a0bb4e4e5a54
-- title:
--   Parabolic: levi Proj inclusion
-- statement:
--   The Parabolic construction uses the levi Proj inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L98-L106

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV GlobalTheory.FiniteGL GlobalTheory.PRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.Parabolic
variable {k : Type} [Field k] {N : ℕ}

theorem GlobalTheory.Parabolic.leviProj_inclusion (b : Fin N → ℕ) (m : levi k b) :
    leviProj b (Subgroup.inclusion (levi_le_blockTri b) m) = m := by sorry
