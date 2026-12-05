-- Prove2me | Theorems.hex_dd.hex_54.Thm_GlobalTheory_LevelUnif_dvd_of_val_lt_one
-- name    : GlobalTheory.LevelUnif.dvd_of_val_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:43.146466+00:00
-- url     : https://prove2.me/theorems/dd545c0b-99bf-5704-8535-623e99e8ec99
-- title:
--   Level Unif: dvd of val lt one
-- statement:
--   The Level Unif construction uses the dvd of val lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDvdOfAdicValuationLtOne.lean#L55-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDvdOfAdicValuationLtOne.lean#L55-L86

import Mathlib
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizer
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDvdOfAdicValuationLtOne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelUnif
open GlobalTheory.LevelHecke

theorem GlobalTheory.LevelUnif.dvd_of_val_lt_one : ∀ (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (A : Formalism.L2.Forms.AtTTied u)
    (v : HeightOneSpectrum (𝓞 D.host.F)) (_ : (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal)
    (a : v.adicCompletionIntegers D.host.F) (_ : Valued.v (a : v.adicCompletion D.host.F) < 1),
    ∃ b : v.adicCompletionIntegers D.host.F, a = (((D.mem u).A.T : ℕ) : v.adicCompletionIntegers D.host.F) * b := by sorry
