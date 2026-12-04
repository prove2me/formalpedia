-- Prove2me | Theorems.hex_e9.hex_28.Thm_GlobalTheory_SphereMeanFrame_eval_linSubst
-- name    : GlobalTheory.SphereMeanFrame.eval_linSubst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:40:07.69119+00:00
-- url     : https://prove2.me/theorems/e928d745-c7e8-5468-a58c-48674a694bbe
-- title:
--   Sphere Mean Frame: eval lin Subst
-- statement:
--   The Sphere Mean Frame construction uses the eval lin Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereMeanEqOfFrameNormEq.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereMeanEqOfFrameNormEq.lean#L27-L33

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SjIffJensenInequality
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory
open GlobalTheory GlobalTheory.SphereMeanFrame
open GlobalTheory.IndefiniteRowSideFullHecke.UnitSphereMeasure
set_option autoImplicit false
open MvPolynomial NumberField Module MeasureTheory

theorem GlobalTheory.SphereMeanFrame.eval_linSubst {B N n : ℕ} (M : Matrix (Fin N) (Fin n) ℂ)
    (f : MvPolynomial (Fin B × Fin N) ℂ) (u : Fin B × Fin n → ℂ) :
    eval u (_root_.GlobalTheory.ChowHt.linSubst M f) =
      eval (fun p : Fin B × Fin N => ∑ k, M p.2 k * u (p.1, k)) f := by sorry
