-- Prove2me | Theorems.hex_f1.hex_73.Thm_KStar_Ram_fieldChars_lattice
-- name    : KStar.Ram.fieldChars_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:47.129256+00:00
-- url     : https://prove2.me/theorems/f17331ab-5b18-55d8-b327-c4688c899cf1
-- title:
--   Ram: field Chars lattice
-- statement:
--   The Ram construction uses the field Chars lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ExistsIsPrimitiveRootIff.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ExistsIsPrimitiveRootIff.lean#L69-L81

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_bc.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDisc
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_52.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsIsPrimitiveRootIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open NumberField DirichletCharacter IsCyclotomicExtension.Rat
open scoped Pointwise
variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem KStar.Ram.fieldChars_lattice :
    Function.Bijective (fun E : IntermediateField ℚ K => fieldChars N E) ∧
      ∀ E E' : IntermediateField ℚ K, (fieldChars N E ≤ fieldChars N E' ↔ E ≤ E') ∧
        fieldChars N (E ⊔ E') = fieldChars N E ⊔ fieldChars N E' ∧
        fieldChars N (E ⊓ E') = fieldChars N E ⊓ fieldChars N E' ∧
        charKer (fieldChars N E) = fieldUnits N E := by sorry
