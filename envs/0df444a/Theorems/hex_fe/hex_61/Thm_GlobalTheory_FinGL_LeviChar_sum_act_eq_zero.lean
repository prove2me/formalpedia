-- Prove2me | Theorems.hex_fe.hex_61.Thm_GlobalTheory_FinGL_LeviChar_sum_act_eq_zero
-- name    : GlobalTheory.FinGL.LeviChar.sum_act_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:48.215363+00:00
-- url     : https://prove2.me/theorems/fe6166b3-3753-452d-ab2c-1aa668a03ff2
-- title:
--   Levi Char: sum act eq zero
-- statement:
--   The Levi Char construction uses the sum act eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularPrimitiveCharacters.lean#L93-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularPrimitiveCharacters.lean#L93-L134

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsStandardUnipotentRadicalBijOnNilradicalStatement
import Definitions.hex_6d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveExtendZeroOfSumUnipotentRadical
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterOfProductStatement
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularPrimitiveCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI Formalism.L2.DIV GlobalTheory.FinGL
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviChar
variable {F : Type} [Field F] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FinGL.LeviChar.sum_act_eq_zero {b : Fin r → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin r) (he : ∀ x y, b (e x) = b (e y) ↔ x.1 = y.1)
    {σ : Representation ℂ (blockTri (κ := F) b) V} (hσ : IsCuspDatum b σ) (c : ι) (a : ℕ) (h0 : 0 < a)
    (h1 : a < d c) (H : Subgroup (GL (Fin (d c)) F)) [Fintype H]
    (hH : (H : Set (GL (Fin (d c)) F)) = {u : GL (Fin (d c)) F | ∀ i j : Fin (d c),
      (u : Matrix (Fin (d c)) (Fin (d c)) F) i j = (if i = j then 1 else 0) ∨ (i.val < a ∧ a ≤ j.val)}) :
    ∑ u : H, σ (diagHom b e he (Pi.mulSingle c (u : GL (Fin (d c)) F))) = 0 := by sorry
