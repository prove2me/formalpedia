-- Prove2me | Theorems.hex_fb.hex_ee.Thm_GlobalTheory_T_intertwiner_eq_zero_of_vanish_on_highest
-- name    : GlobalTheory.T.intertwiner_eq_zero_of_vanish_on_highest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:14:46.513692+00:00
-- url     : https://prove2.me/theorems/fbee1cee-3131-5d2f-91d6-5cb9cdf9844d
-- title:
--   T: intertwiner eq zero of vanish on highest
-- statement:
--   The T construction uses the intertwiner eq zero of vanish on highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntertwinerEqZeroOfVanishOnHighestStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntertwinerEqZeroOfVanishOnHighestStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ff.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerEqZeroOfVanishOnHighest
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_4a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerEqZeroOfVanishOnHighestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intertwiner_eq_zero_of_vanish_on_highest : ∀ {n : ℕ} (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [AddCommGroup V] [Module ℂ V] (G : Fin n → Fin n → Module.End ℂ H) (D : Fin n → Fin n → Module.End ℂ V), Formalism.REAL.GlRel G → (∀ a b (x y : H), ⟪G a b x, y⟫_ℂ = ⟪x, G b a y⟫_ℂ) → ∀ R : H →ₗ[ℂ] V, (∀ a b w, R (G a b w) = D a b (R w)) → (∀ (μ : Fin n → ℝ) (v : H), Formalism.REAL.KHighest (fun _ => true) G μ v → R v = 0) → R = 0 := by sorry
