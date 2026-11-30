-- Prove2me | Theorems.hex_e4.hex_76.Thm_GlobalTheory_Harm_eval_colSubst
-- name    : GlobalTheory.Harm.eval_colSubst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:38.127619+00:00
-- url     : https://prove2.me/theorems/e4763764-5404-5fea-b945-a147ba0a4591
-- title:
--   Harm: eval col Subst
-- statement:
--   The Harm construction uses the eval col Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L333-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L333-L344

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
omit [Fintype κ]

theorem GlobalTheory.Harm.eval_colSubst (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (z : Var T p q κ' → R)
    (P : Poly R T p q κ) :
    eval z (colSubst A B P) = eval (fun v => match v with
      | (t, Sum.inl a, k) => (A t *ᵥ fun l => z (xVar t a l)) k
      | (t, Sum.inr b, k) => ((fun l => z (yVar t b l)) ᵥ* B t) k) P := by sorry
