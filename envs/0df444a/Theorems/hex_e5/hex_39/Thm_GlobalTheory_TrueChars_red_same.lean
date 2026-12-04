-- Prove2me | Theorems.hex_e5.hex_39.Thm_GlobalTheory_TrueChars_red_same
-- name    : GlobalTheory.TrueChars.red_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:11.068153+00:00
-- url     : https://prove2.me/theorems/e539da6c-6e1f-5e94-a962-7012b49f01a1
-- title:
--   True Chars: red same
-- statement:
--   The True Chars construction uses the red same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L199-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L199-L237

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.TrueChars.red_same (hX : X.Ok) (hPr : Pr.Ok) {i : Fin 2} {w w' : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i)
    (hw' : w' ∈ Pr.vG i) (φ : (𝓞 X.E ⧸ w.asIdeal) ≃+* ZMod (Pr.g i)) (φ' : (𝓞 X.E ⧸ w'.asIdeal) ≃+* ZMod (Pr.g i))
    {x : X.E} (hx : x ∈ X.Kq) (hi : IntAt w x) (hi' : IntAt w' x) : φ (redP w x) = φ' (redP w' x) := by sorry
