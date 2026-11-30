-- Prove2me | Theorems.hex_dd.hex_95.Thm_GlobalTheory_ResSel_AltSpan_comb_vanish
-- name    : GlobalTheory.ResSel.AltSpan.comb_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:36:19.618187+00:00
-- url     : https://prove2.me/theorems/dd95ac99-4a44-5a46-9152-31f297917c5d
-- title:
--   Alt Span: comb vanish
-- statement:
--   The Alt Span construction uses the comb vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanTwoOfGaloisHypothesis.lean#L96-L108

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)

theorem GlobalTheory.ResSel.AltSpan.comb_vanish (hspan : Submodule.span K (Set.range T) = ⊤) {n : ℕ} (u w : Fin n → Fin r → K)
    (h : ∀ g, ∑ a, (T g *ᵥ u a) ⬝ᵥ w a = 0) (j : Fin r) : ∑ a, w a j • u a = 0 := by sorry
