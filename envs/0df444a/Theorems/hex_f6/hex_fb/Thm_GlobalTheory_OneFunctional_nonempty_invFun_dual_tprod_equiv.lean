-- Prove2me | Theorems.hex_f6.hex_fb.Thm_GlobalTheory_OneFunctional_nonempty_invFun_dual_tprod_equiv
-- name    : GlobalTheory.OneFunctional.nonempty_invFun_dual_tprod_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:47.458247+00:00
-- url     : https://prove2.me/theorems/f6fb05f5-df4b-5471-9c57-9742b5e2f9f7
-- title:
--   One Functional: nonempty inv Fun dual tprod equiv
-- statement:
--   The One Functional construction uses the nonempty inv Fun dual tprod equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunDualTprodEquiv.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunDualTprodEquiv.lean#L9-L44

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquiv
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.nonempty_invFun_dual_tprod_equiv (G V W : Type) [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Nonempty (invFun (ρ.dual.tprod σ) ≃ₗ[ℂ] σ.IntertwiningMap ρ) := by sorry
