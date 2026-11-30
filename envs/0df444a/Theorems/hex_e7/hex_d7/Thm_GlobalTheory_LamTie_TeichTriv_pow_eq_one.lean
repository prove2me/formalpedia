-- Prove2me | Theorems.hex_e7.hex_d7.Thm_GlobalTheory_LamTie_TeichTriv_pow_eq_one
-- name    : GlobalTheory.LamTie.TeichTriv.pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:07:12.910019+00:00
-- url     : https://prove2.me/theorems/e7d7fbd5-bf23-5dfb-9d74-0b97bfcab821
-- title:
--   Teich Triv: pow eq one
-- statement:
--   The Teich Triv construction uses the pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L63-L65

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {H} {χ χ' : Formalism.L2.Host.HChar H.E}
open GlobalTheory.LamTie.TeichTriv

theorem GlobalTheory.LamTie.TeichTriv.pow_eq_one (h : TeichTriv H χ) {w : HeightOneSpectrum (𝓞 H.E)} (hw : OverP H H.pde w ∨ OverP H H.pde' w)
    {x : (w.adicCompletion H.E)ˣ} (hx : IsUnitAt w x) : ∃ n : ℕ, χ.loc w x ^ (Ideal.absNorm w.asIdeal ^ n) = 1 := by sorry
