-- Prove2me | Theorems.hex_f3.hex_14.Thm_GlobalTheory_Harm_exists_linearEquiv_apply_eq
-- name    : GlobalTheory.Harm.exists_linearEquiv_apply_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:02:02.935981+00:00
-- url     : https://prove2.me/theorems/f314622a-76c5-44cd-bafe-9be08e8bfef4
-- title:
--   Harm: exists linear Equiv apply eq
-- statement:
--   The Harm construction uses the exists linear Equiv apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L13-L23

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]

theorem GlobalTheory.Harm.exists_linearEquiv_apply_eq [FiniteDimensional K V] [FiniteDimensional K V']
    (hd : finrank K V = finrank K V') {v : ι → V} {w : ι → V'} (hv : LinearIndependent K v)
    (hw : LinearIndependent K w) : ∃ e : V ≃ₗ[K] V', ∀ i, e (v i) = w i := by sorry
