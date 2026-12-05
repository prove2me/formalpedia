-- Prove2me | Theorems.hex_fb.hex_11.Thm_GlobalTheory_SphPar_Tj_eq_of_isUnifV
-- name    : GlobalTheory.SphPar.Tj_eq_of_isUnifV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:01:56.059561+00:00
-- url     : https://prove2.me/theorems/fb1144ce-e172-508c-93e3-5144b345f8bc
-- title:
--   Sph Par: Tj eq of is Unif V
-- statement:
--   The Sph Par construction uses the Tj eq of is Unif V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalCoefficientElementarySymm.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalCoefficientElementarySymm.lean#L36-L50

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.SphPar

theorem GlobalTheory.SphPar.Tj_eq_of_isUnifV (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n k : ℕ)
    {ϖ ϖ' : P.adicCompletion E} (h : IsUnifV E P ϖ) (h' : IsUnifV E P ϖ') :
    Tj ℂ n (Ov E P) ϖ' k = Tj ℂ n (Ov E P) ϖ k := by sorry
