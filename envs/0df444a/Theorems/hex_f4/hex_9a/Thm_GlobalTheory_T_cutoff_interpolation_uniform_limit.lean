-- Prove2me | Theorems.hex_f4.hex_9a.Thm_GlobalTheory_T_cutoff_interpolation_uniform_limit
-- name    : GlobalTheory.T.cutoff_interpolation_uniform_limit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:02.785257+00:00
-- url     : https://prove2.me/theorems/f49a2da7-788b-42dc-82ce-e474653bbda6
-- title:
--   T: cutoff interpolation uniform limit
-- statement:
--   The T construction uses the cutoff interpolation uniform limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_e4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutoff_interpolation_uniform_limit : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {Cμ κ : ℝ} {χ : ℝ → ℝ}, IsCutoff χ → 2 * Cμ + 2 < κ → ∀ {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ}, IsPosFrame U H₀ → IsPosFrame U H → ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) → PowComparable U r Cμ H₀ H → ∀ K : Set (ι → ℂ), IsCompact K → K ⊆ U → ∀ (k : ℕ) (a b : n), TendstoUniformlyOn (fun (R : ℝ) z => iteratedFDeriv ℝ k (fun x => interp H₀ H (cutWeight χ κ R r) x a b) z) (iteratedFDeriv ℝ k fun x => H x a b) atTop K := by sorry
