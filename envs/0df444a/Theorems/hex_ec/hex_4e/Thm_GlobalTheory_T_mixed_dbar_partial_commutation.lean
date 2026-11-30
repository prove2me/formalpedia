-- Prove2me | Theorems.hex_ec.hex_4e.Thm_GlobalTheory_T_mixed_dbar_partial_commutation
-- name    : GlobalTheory.T.mixed_dbar_partial_commutation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:24.05736+00:00
-- url     : https://prove2.me/theorems/ec4e6b5a-f287-46e5-a416-2c486b50cad4
-- title:
--   T: mixed dbar partial commutation
-- statement:
--   The T construction uses the mixed dbar partial commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutationStatement.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutationStatement.lean#L9-L19

import Mathlib
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mixed_dbar_partial_commutation : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf01 : ∀ v, Differentiable ℝ (fun z => d01 f z v)) (hf10 : ∀ v, Differentiable ℝ (fun z => d10 f z v))
    (hψ10 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hmix : ∀ z v w, d01 (fun z' => d10 f z' v) z w = d10 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ),
    dbarF (dbarAdjF G ψ f) z + dbarAdjF G ψ (dbarF f) z =
      -(∑ a, ∑ c, G a c • (d10 (fun z' => d01 f z' (ev c)) z (ev a) + d10 ψ z (ev a) • d01 f z (ev c))) -
      ∑ a, ∑ c, ∑ d, (G a c * d01 (fun z' => d10 ψ z' (ev a)) z (ev d)) •
        wedge (dzb 0 d) (contr (dzb 0 c) (f z)) := by sorry
