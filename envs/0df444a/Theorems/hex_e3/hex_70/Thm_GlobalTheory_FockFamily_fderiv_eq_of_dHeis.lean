-- Prove2me | Theorems.hex_e3.hex_70.Thm_GlobalTheory_FockFamily_fderiv_eq_of_dHeis
-- name    : GlobalTheory.FockFamily.fderiv_eq_of_dHeis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:18.871656+00:00
-- url     : https://prove2.me/theorems/e370096c-a4d8-5526-9f5d-228bf93321f4
-- title:
--   Fock Family: fderiv eq of d Heis
-- statement:
--   The Fock Family construction uses the fderiv eq of d Heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqExpFockGaussianFormOfHeisenbergDerivativeEq.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqExpFockGaussianFormOfHeisenbergDerivativeEq.lean#L10-L21

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqExpFockGaussianFormOfHeisenbergDerivativeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FockFamily

theorem GlobalTheory.FockFamily.fderiv_eq_of_dHeis {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : (V × V) →ₗ[ℝ] (V × V)) (hB : IsUnit (blockB J)) (g : V → ℂ)
    (heq : ∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) (x y : V) :
    fderiv ℝ g x y = 2 * fockForm β J x y * g x := by sorry
