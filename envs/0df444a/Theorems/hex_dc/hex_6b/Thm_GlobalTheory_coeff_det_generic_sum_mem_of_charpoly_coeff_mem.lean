-- Prove2me | Theorems.hex_dc.hex_6b.Thm_GlobalTheory_coeff_det_generic_sum_mem_of_charpoly_coeff_mem
-- name    : GlobalTheory.coeff_det_generic_sum_mem_of_charpoly_coeff_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:47.364296+00:00
-- url     : https://prove2.me/theorems/dc6bd54f-a20a-54da-a8f6-1e604f42bfcb
-- title:
--   Global Theory: coeff det generic sum mem of charpoly coeff mem
-- statement:
--   The Global Theory construction uses the coeff det generic sum mem of charpoly coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L153-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L153-L196

import Mathlib
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemOfCharpolyCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory

theorem GlobalTheory.coeff_det_generic_sum_mem_of_charpoly_coeff_mem :
    ∀ {O X G : Type} [CommRing O] [Monoid G] (T : Subalgebra O (X → O)) (n : ℕ)
      (r : X → G →* Matrix (Fin n) (Fin n) O),
      (∀ g j, (fun x => (r x g).charpoly.coeff j) ∈ T) →
      ∀ (m : ℕ) (g : Fin m → G) (d : Fin m →₀ ℕ),
        (fun x => MvPolynomial.coeff d (Matrix.det (∑ k,
          (MvPolynomial.X k : MvPolynomial (Fin m) O) • (r x (g k)).map MvPolynomial.C))) ∈ T := by sorry
