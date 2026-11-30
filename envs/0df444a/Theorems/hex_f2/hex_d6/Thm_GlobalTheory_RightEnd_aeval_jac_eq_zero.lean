-- Prove2me | Theorems.hex_f2.hex_d6.Thm_GlobalTheory_RightEnd_aeval_jac_eq_zero
-- name    : GlobalTheory.RightEnd.aeval_jac_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:01.790432+00:00
-- url     : https://prove2.me/theorems/f2d67a2f-f03e-5818-8d83-3d16268e526f
-- title:
--   Right End: aeval jac eq zero
-- statement:
--   The Right End construction uses the aeval jac eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L281-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L281-L326

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β n : Type} [Fintype β] [LinearOrder β] [Fintype n] [DecidableEq n]
  {X X' : β → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Fintype (X' j)] [∀ j, DecidableEq (X' j)]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.RightEnd.aeval_jac_eq_zero (e : (Σ j, X j) ≃ n) (f : (Σ j, X' j) ≃ n) (κ : ∀ j, X j ≃ X' j)
    (h : ∀ a i, e ⟨a, i⟩ = f ⟨a, κ a i⟩) {π : Representation ℂ (GL n k) V}
    {τ : Representation ℂ (GL n k) W} (p : V →ₗ[ℂ] W) (hp : ∀ g v, p (π g v) = τ g (p v))
    (hs : Function.Surjective p) (s : β → kˣ) (q : ℂ[X])
    (hq : aeval (jac e π (scalars X s)) q = 0) : aeval (jac f τ (scalars X' s)) q = 0 := by sorry
