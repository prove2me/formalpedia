-- Prove2me | Theorems.hex_f0.hex_d4.Thm_GlobalTheory_CurvRemainder_proj_le
-- name    : GlobalTheory.CurvRemainder.proj_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:38:32.122039+00:00
-- url     : https://prove2.me/theorems/f0d43a9b-a96a-4616-bacb-2558d036117d
-- title:
--   Curv Remainder: proj le
-- statement:
--   The Curv Remainder construction uses the proj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L68-L76

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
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
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.proj_le {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {X p q : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ p w + (σ : ℂ) * form P q w) (u : n → ℂ) :
    (1 - σ) * (form P₀ p p).re + σ * (form P q q).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re
      ≤ (1 - σ) * (form P₀ (p - u) (p - u)).re + σ * (form P (q - u) (q - u)).re := by sorry
