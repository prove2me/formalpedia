-- Prove2me | Theorems.hex_fd.hex_68.Thm_GlobalTheory_WeylGL_intM_doset
-- name    : GlobalTheory.WeylGL.intM_doset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:45:08.140423+00:00
-- url     : https://prove2.me/theorems/fd687bd2-fea0-58f8-b32d-ee56b35038ad
-- title:
--   Weyl GL: int M doset
-- statement:
--   The Weyl GL construction uses the int M doset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L193-L196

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

theorem GlobalTheory.WeylGL.intM_doset {g x : GL (Fin n) (P.adicCompletion E)} (hg : IntM g)
    (hx : ∃ c ∈ GLint (Fin n) (Ov E P), ∃ d ∈ GLint (Fin n) (Ov E P), x = c * g * d) : IntM x := by sorry
