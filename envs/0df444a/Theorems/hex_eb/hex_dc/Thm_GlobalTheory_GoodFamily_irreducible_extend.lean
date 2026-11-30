-- Prove2me | Theorems.hex_eb.hex_dc.Thm_GlobalTheory_GoodFamily_irreducible_extend
-- name    : GlobalTheory.GoodFamily.irreducible_extend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:51:18.607496+00:00
-- url     : https://prove2.me/theorems/ebdc55df-5666-5627-91d7-588ae5814623
-- title:
--   Good Family: irreducible extend
-- statement:
--   The Good Family construction uses the irreducible extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodCharsGoodFamilyOfProductIrreducible.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodCharsGoodFamilyOfProductIrreducible.lean#L44-L53

import Mathlib
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
import Definitions.hex_a0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldAbelianByPrimePower
import Definitions.hex_02.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfVirtualAndCharacter
import Definitions.hex_78.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MemVirtualCharactersOfAbelianByPrimePower
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_AsAlgebraHomSurjectiveOfFinrankIntertwiningMapEq
import Definitions.hex_dd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingCharacterEqFinrankInte
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharacterExtendScalarsRep
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_b1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingEqZeroOfDistinctIrredu
import Definitions.hex_4a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCharsGoodFamilyOfProductIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodFamily
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.BI GlobalTheory.GoodCharsCompare Formalism.MainNotions.PrimeDegreeVariant
open scoped MonoidAlgebra

theorem GlobalTheory.GoodFamily.irreducible_extend (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K] [CharZero L] {G : Type} [Group G]
    [Finite G] {n : ℕ} (ρ : Representation K G (Fin n → K))
    (h : Module.finrank K (Representation.IntertwiningMap ρ ρ) = 1) : (extendScalarsRep K L ρ).IsIrreducible := by sorry
