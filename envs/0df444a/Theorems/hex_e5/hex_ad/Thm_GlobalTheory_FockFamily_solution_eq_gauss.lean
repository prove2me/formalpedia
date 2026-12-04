-- Prove2me | Theorems.hex_e5.hex_ad.Thm_GlobalTheory_FockFamily_solution_eq_gauss
-- name    : GlobalTheory.FockFamily.solution_eq_gauss
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:06:33.477587+00:00
-- url     : https://prove2.me/theorems/e5ade1d7-96d2-52d2-9686-47d5e758e5a0
-- title:
--   Fock Family: solution eq gauss
-- statement:
--   The Fock Family construction uses the solution eq gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqExpFockGaussianFormOfHeisenbergDerivativeEq.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqExpFockGaussianFormOfHeisenbergDerivativeEq.lean#L23-L52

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

theorem GlobalTheory.FockFamily.solution_eq_gauss {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : (V × V) →ₗ[ℝ] (V × V)) (hB : IsUnit (blockB J)) (g : V → ℂ)
    (hg : Differentiable ℝ g)
    (heq : ∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) (x : V) :
    g x = g 0 * Complex.exp (fockForm β J x x) := by sorry
