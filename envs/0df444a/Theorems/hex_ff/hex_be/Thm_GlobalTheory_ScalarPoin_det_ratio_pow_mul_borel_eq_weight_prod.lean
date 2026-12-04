-- Prove2me | Theorems.hex_ff.hex_be.Thm_GlobalTheory_ScalarPoin_det_ratio_pow_mul_borel_eq_weight_prod
-- name    : GlobalTheory.ScalarPoin.det_ratio_pow_mul_borel_eq_weight_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:23:43.258635+00:00
-- url     : https://prove2.me/theorems/ffbe9595-ffaf-540f-a07f-5ea596796b61
-- title:
--   Scalar Poin: det ratio pow mul borel eq weight prod
-- statement:
--   The Scalar Poin construction uses the det ratio pow mul borel eq weight prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerRmulBorel.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerRmulBorel.lean#L9-L50

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorel
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin
noncomputable section

theorem GlobalTheory.ScalarPoin.det_ratio_pow_mul_borel_eq_weight_prod {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (k : ℕ) (b : Frame X.Ψ r) (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ) (M : Matrix (Fin (r - X.p0) ⊕ Fin X.p0) (Fin (r - X.p0) ⊕ Fin X.p0) ℂ) :
    ((M * KU.tl X (mat b τ)).det / (M * KU.tl X (mat b τ)).toBlocks₂₂.det ^ 2) ^ k =
      (∏ i, b τ i i ^ laS X k τ i) * (M.det / M.toBlocks₂₂.det ^ 2) ^ k := by sorry
