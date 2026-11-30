-- Prove2me | Theorems.hex_e5.hex_d9.Thm_GlobalTheory_TypePlace_type_prime_places
-- name    : GlobalTheory.TypePlace.type_prime_places
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:11:26.606943+00:00
-- url     : https://prove2.me/theorems/e5d9ad62-47f4-5805-9716-41e0d8df2b1b
-- title:
--   Type Place: type prime places
-- statement:
--   The Type Place construction uses the type prime places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfStabilizerTrivial.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfStabilizerTrivial.lean#L42-L56

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
import Definitions.hex_72.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfStabilizerTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.TypePlace

theorem GlobalTheory.TypePlace.type_prime_places : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k → (∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), finrank ℚ_[D.nd.l i] ↥(D.nbr i w hw).Kw.1 = 1 ∧ ∀ w', IsConjPl D.host w w' → w' ≠ w) ∧ ∀ a b : D.host.E →+* Om (D.nd.l i), (∀ x : 𝓞 D.host.E, ‖a x‖ < 1 ↔ ‖b x‖ < 1) → a = b := by sorry
