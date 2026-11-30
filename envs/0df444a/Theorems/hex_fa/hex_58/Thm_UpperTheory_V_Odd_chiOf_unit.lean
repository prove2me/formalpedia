-- Prove2me | Theorems.hex_fa.hex_58.Thm_UpperTheory_V_Odd_chiOf_unit
-- name    : UpperTheory.V.Odd.chiOf_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:02:46.28536+00:00
-- url     : https://prove2.me/theorems/fa5840a5-1fad-4efe-a658-6a291082573c
-- title:
--   Odd: chi Of unit
-- statement:
--   The Odd construction uses the chi Of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean#L75-L77

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern
open UpperTheory UpperTheory.V UpperTheory.V.Odd
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Odd.chiOf_unit {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) {O : Subalgebra ℤ_[l] (PadicAlgCl l)}
    (ψ : (E ≃ₐ[ℚ] E) →* Oˣ) (b : (ZMod N)ˣ) : chiOf ρ ψ (b : ZMod N) = (((ψ (ρ b) : Oˣ) : O) : PadicAlgCl l) := by sorry
