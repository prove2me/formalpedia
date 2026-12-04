-- Prove2me | Theorems.hex_ea.hex_29.Thm_UpperTheory_V_GC_genDec
-- name    : UpperTheory.V.GC.genDec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:58.045046+00:00
-- url     : https://prove2.me/theorems/ea296362-3aab-5b9f-abed-09156812b1f0
-- title:
--   GC: gen Dec
-- statement:
--   The GC construction uses the gen Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GenDec.lean#L241-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GenDec.lean#L241-L276

import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_a2.hex_d2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ChoiceFunction
import Definitions.hex_18.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GenDec
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.genDec :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 F) ∈ v.asIdeal → (∃ g ∈ Dec (F := F) A, cycMod F Ω l 1 g ≠ 1) →
    ∀ K : Subgroup (G F Ω), K.Normal → IsOpen (K : Set (G F Ω)) → ¬ l ∣ K.index →
    ∃ (u : Fin (locDeg v) → Dec (F := F) A) (a₀ : Fin (locDeg v)), (∀ a, (u a).1 ∈ Ine (F := F) A ∧ (u a).1 ∈ K) ∧ (∀ a, a ≠ a₀ → cycZ F Ω l (u a).1 = 1) ∧
    ∀ (B : Type) [CommGroup B] [Finite B], IsPGroup l B → ∀ χ : Dec (F := F) A →* B, IsOpen (χ.ker : Set (Dec (F := F) A)) → (∀ a, χ (u a) = 1) → ∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A → χ g = 1 := by sorry
