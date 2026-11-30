-- Prove2me | Theorems.hex_ee.hex_2f.Thm_UpperTheory_V_ML_pick
-- name    : UpperTheory.V.ML.pick
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:32:08.752339+00:00
-- url     : https://prove2.me/theorems/ee2f5e97-eb8a-5065-add8-7964b3b0c885
-- title:
--   ML: pick
-- statement:
--   The ML construction uses the pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/AddPowNsmul.lean#L175-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/AddPowNsmul.lean#L175-L277

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_RadEqv
import Definitions.hex_c2.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ChebQ
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_26.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AddPowNsmul
import Definitions.hex_11.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AddPowNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise

theorem UpperTheory.V.ML.pick :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (N₀ m F r n n' T : ℕ) (α : G ℚ Ω →* Oˣ), Dat l N₀ m F α → r.Prime → r.Coprime F → T ≠ 0 →
    ∀ ν c : G ℚ Ω → QO l O, IsNu (l ^ m) F n (dualChar l α) ν → IsNu (l ^ m) F n' α c → (∃ u ∈ fixMu ℚ Ω F, c u ≠ 0) →
    ∃ (q : ℕ) (A : ValuationSubring Ω) (φ : G ℚ Ω), AdmP l F r q ∧ ¬ q ∣ T ∧ Over A q ∧ IsFrob (F := ℚ) A q φ ∧ c φ ≠ 0 ∧ ∀ u ∈ fixMu ℚ Ω F, ∃ y : O, ν u = y • ν φ := by sorry
