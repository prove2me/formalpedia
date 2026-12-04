-- Prove2me | Theorems.hex_f0.hex_f8.Thm_GlobalTheory_WeylGL_gen_nat
-- name    : GlobalTheory.WeylGL.gen_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:16:26.949311+00:00
-- url     : https://prove2.me/theorems/f0f8c7c0-ec81-5adf-af41-1959cc28c82e
-- title:
--   Weyl GL: gen nat
-- statement:
--   The Weyl GL construction uses the gen nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L208-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L208-L264

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {ϖ : P.adicCompletion E}

theorem GlobalTheory.WeylGL.gen_nat (h0 : ϖ ≠ 0) (hu : IsUnifV E P ϖ) (A : Submodule ℂ (GL (Fin n) (P.adicCompletion E) → ℂ))
    (hT : ∀ j ≤ n, Tj ℂ n (Ov E P) ϖ j ∈ A)
    (hc : ∀ f ∈ A, ∀ f' ∈ A, conv (GLint (Fin n) (Ov E P)) f f' ∈ A) :
    ∀ (s q : ℕ) (d : Fin n → ℕ), Antitone d → ∑ i, d i = s → ∑ i, d i ^ 2 = q →
      dosetInd ℂ (GLint (Fin n) (Ov E P)) (tor h0 fun i => (d i : ℤ)) ∈ A := by sorry
