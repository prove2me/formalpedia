-- Prove2me | Theorems.hex_ee.hex_2c.Thm_GlobalTheory_CompanionTheory_DiracK_s_gl
-- name    : GlobalTheory.CompanionTheory.DiracK.s_gl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:13:24.763237+00:00
-- url     : https://prove2.me/theorems/ee2ccd00-1d3b-596b-8891-28f94ce6c999
-- title:
--   Dirac K: s gl
-- statement:
--   The Dirac K construction uses the s gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L75-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L75-L102

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
variable {g}
variable (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
include hg

theorem GlobalTheory.CompanionTheory.DiracK.s_gl : Formalism.REAL.GlRel (sF g) := by sorry
