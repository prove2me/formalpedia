-- Prove2me | Theorems.hex_f5.hex_c1.Thm_UpperTheory_V_Odd_atPrime
-- name    : UpperTheory.V.Odd.atPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:39:26.431474+00:00
-- url     : https://prove2.me/theorems/f5c1caf2-ca92-5ade-9b56-34c53ac34a7c
-- title:
--   Odd: at Prime
-- statement:
--   The Odd construction uses the at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AtPrime.lean#L56-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AtPrime.lean#L56-L96

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_c2.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaDecompSign
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_3f.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_PsiReal
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ChiFacts
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_13.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActConj
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.atPrime :
    PsiBound → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l), l ≠ 2 → ¬ l ∣ Module.finrank ℚ E → ∀ e : ℕ, 1 ≤ e → minusLen D e ≠ ⊤ ∧ ∃ T : Finset (DirichletCharacter (PadicAlgCl l) N), (T : Set _) ⊆ charSet (PadicAlgCl l) (parE ρ (e + 1)) ∧ ((minusLen D e).toNat : ℝ) * Real.log l ≤ ∑ χ ∈ T, -Real.log ‖alN (e + 1) χ‖ := by sorry
