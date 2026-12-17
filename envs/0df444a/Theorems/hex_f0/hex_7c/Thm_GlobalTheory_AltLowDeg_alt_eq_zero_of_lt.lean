-- Prove2me | Theorems.hex_f0.hex_7c.Thm_GlobalTheory_AltLowDeg_alt_eq_zero_of_lt
-- name    : GlobalTheory.AltLowDeg.alt_eq_zero_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:04.976207+00:00
-- url     : https://prove2.me/theorems/f07c586c-2a55-5f3a-a464-e6fb360d487f
-- title:
--   Alt Low Deg: alt eq zero of lt
-- statement:
--   The Alt Low Deg construction uses the alt eq zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L54-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L54-L72

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.AltLowDeg

theorem GlobalTheory.AltLowDeg.alt_eq_zero_of_lt (n : ℕ) (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    (P : MvPolynomial (Fin n) ℝ) (d : ℕ) (hP : P.IsHomogeneous d) (hd : d < ∑ i : Fin n, (i : ℕ)) :
    ψ P = 0 := by sorry
