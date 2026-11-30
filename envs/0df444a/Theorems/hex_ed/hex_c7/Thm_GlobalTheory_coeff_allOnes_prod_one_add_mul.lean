-- Prove2me | Theorems.hex_ed.hex_c7.Thm_GlobalTheory_coeff_allOnes_prod_one_add_mul
-- name    : GlobalTheory.coeff_allOnes_prod_one_add_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:12.291647+00:00
-- url     : https://prove2.me/theorems/edc7156d-fd98-4c6c-9a69-5442d6a0ae47
-- title:
--   Global Theory: coeff all Ones prod one add mul
-- statement:
--   The Global Theory construction uses the coeff all Ones prod one add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAllOnesProdOneAddMul.lean#L6-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAllOnesProdOneAddMul.lean#L6-L49

import Mathlib
import Definitions.hex_37.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAllOnesProdOneAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.coeff_allOnes_prod_one_add_mul {σ : Type} {L : ℕ} (m : Fin L → MvPolynomial σ ℂ)
    (a : MvPolynomial σ ℂ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin L => (1 : ℕ))
      (MvPolynomial.sumAlgEquiv ℂ (Fin L) σ ((∏ i, (1 + MvPolynomial.X (Sum.inl i) *
        MvPolynomial.rename Sum.inr (m i))) * MvPolynomial.rename Sum.inr a)) = (∏ i, m i) * a := by sorry
