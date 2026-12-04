-- Prove2me | Theorems.hex_dd.hex_74.Thm_UpperTheory_V_GC_h1
-- name    : UpperTheory.V.GC.h1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:44.058995+00:00
-- url     : https://prove2.me/theorems/dd743044-947d-5b11-a816-baf399d5b982
-- title:
--   GC: h1
-- statement:
--   The GC construction uses the h1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/CastToZModPowOne.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/CastToZModPowOne.lean#L18-L47

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_5c.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_CharacterH1GaloisQuotient
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_CastToZModPowOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.h1 :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → Finite k → (∀ v, ∃ s, Φ.om k (Φ.loc v s) ≠ 1) → ∀ C₀ : ℕ, clRk l (K ⊓ (cycMod F Ω l 1).ker) ≤ C₀ → Module.rank k (H1C (k := k) (W := k) Φ.loc (chRep (1 : Φ.Γ →* kˣ)) fun _ => ⊤) ≤ 1 + C₀ := by sorry
