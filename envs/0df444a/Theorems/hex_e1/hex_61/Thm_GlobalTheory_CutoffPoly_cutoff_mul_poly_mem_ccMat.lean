-- Prove2me | Theorems.hex_e1.hex_61.Thm_GlobalTheory_CutoffPoly_cutoff_mul_poly_mem_ccMat
-- name    : GlobalTheory.CutoffPoly.cutoff_mul_poly_mem_ccMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:07.983165+00:00
-- url     : https://prove2.me/theorems/e1619b1b-87cf-5e49-97d0-95b26acfe98f
-- title:
--   Cutoff Poly: cutoff mul poly mem cc Mat
-- statement:
--   The Cutoff Poly construction uses the cutoff mul poly mem cc Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffMulPolyMemCcMat.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffMulPolyMemCcMat.lean#L22-L40

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffMulPolyMemCcMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
open GlobalTheory GlobalTheory.CutoffPoly

theorem GlobalTheory.CutoffPoly.cutoff_mul_poly_mem_ccMat : ∀ (n : ℕ) (ε : Fin n → Bool) (F : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ F → (∀ x, R ≤ x → F x = 0) → ∀ P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, (fun g : UJ ε => ((F (∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2) : ℝ) : ℂ) * MvPolynomial.eval (Sum.elim (fun z : Fin n × Fin n => (toM g) z.1 z.2) (fun z : Fin n × Fin n => star ((toM g) z.1 z.2))) P) ∈ CcMat (ujMat ε) := by sorry
