-- Prove2me | Theorems.hex_f3.hex_3c.Thm_GlobalTheory_KZ_H3_RelOp_rel_act
-- name    : GlobalTheory.KZ.H3.RelOp.rel_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:28:46.093125+00:00
-- url     : https://prove2.me/theorems/f33c6bff-c5b2-4085-84ea-ebecdcfe90df
-- title:
--   Rel Op: rel act
-- statement:
--   The Rel Op construction uses the rel act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialRelationLinearHeckeStable.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerPotentialRelationLinearHeckeStable.lean#L48-L63

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_21.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerPotentialIncrementLinearLawsStatement
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationLinearHeckeStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.RelOp
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable (X : Tower Ω ε) (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.KZ.H3.RelOp.rel_act (m : Matrix (Fin 2) (Fin 2) ℤ) {b : X.Fn l} {F : ℂ → MvPolynomial (Fin 2) ℤ_[l]} (h : Rel X l b F) :
    Rel X l (X.act l m b) (opP ℤ_[l] m F) := by sorry
