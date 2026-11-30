-- Prove2me | Theorems.hex_f9.hex_b9.Thm_GlobalTheory_AbsIrrDescent_isIrreducible_of_norm_one
-- name    : GlobalTheory.AbsIrrDescent.isIrreducible_of_norm_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:30:45.893192+00:00
-- url     : https://prove2.me/theorems/f9b9478a-cd3d-4987-9466-12412f120854
-- title:
--   Abs Irr Descent: is Irreducible of norm one
-- statement:
--   The Abs Irr Descent construction uses the is Irreducible of norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean#L42-L53

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.AbsIrrDescent

theorem GlobalTheory.AbsIrrDescent.isIrreducible_of_norm_one {k G V : Type} [Field k] [CharZero k] [Group G] [Fintype G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hn : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card G : k)) : ρ.IsIrreducible := by sorry
