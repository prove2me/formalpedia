-- Prove2me | Theorems.hex_f3.hex_09.Thm_GlobalTheory_T_block_point_harmonic_degree_flag
-- name    : GlobalTheory.T.block_point_harmonic_degree_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:47.609462+00:00
-- url     : https://prove2.me/theorems/f3091693-07b7-52c1-8fcd-039a0d1fdeee
-- title:
--   T: block point harmonic degree flag
-- statement:
--   The T construction uses the block point harmonic degree flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockPointHarmonicDegreeFlag.lean#L375-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockPointHarmonicDegreeFlag.lean#L375-L379

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockPointHarmonicDegreeFlag
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
noncomputable section

theorem GlobalTheory.T.block_point_harmonic_degree_flag : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (hh : Pol ι N →ₗ[ℝ] ℝ), (∀ (P : Pol ι N) (d : ℕ), d ≠ dimFl ι N + 1 → P.IsHomogeneous d → hh P = 0) → ∀ (τ σ : ι) (a b : Fin N), (b : ℕ) = a + 1 → (∀ (k : ℕ) (M : Pol ι N), hh ((X (σ, b) - X (σ, a)) ^ (2 * k) * GlobalTheory.BlockPoint.mid (σ, a) (σ, b) M) = GlobalTheory.BlockPoint.oddHarm k * degFl ι N ((X (σ, b) - X (σ, a)) ^ (2 * k - 1) * GlobalTheory.BlockPoint.mid (σ, a) (σ, b) M)) → ∀ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) → hh (pSum τ 2 * rename (swapAt σ a b) Q) - formDeg (bcForm τ * toForm (rename (swapAt σ a b) Q)) = -(hh (pSum τ 2 * Q) - formDeg (bcForm τ * toForm Q)) := by sorry
