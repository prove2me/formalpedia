-- Prove2me | Theorems.hex_e5.hex_7d.Thm_GlobalTheory_DualSub_cupB_left
-- name    : GlobalTheory.DualSub.cupB_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:55:29.406528+00:00
-- url     : https://prove2.me/theorems/e57d35c5-0753-566a-b2ce-a3c19bcd768f
-- title:
--   Dual Sub: cup B left
-- statement:
--   The Dual Sub construction uses the cup B left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualSelmerClassFromCoeffsKilledByMul.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualSelmerClassFromCoeffsKilledByMul.lean#L20-L27

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BkOnLeMapOfSurjectiveStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_f2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualSelmerClassFromCoeffsKilledByMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.DualSub
variable {Γ A M M' : Type} [Group Γ] [TopologicalSpace Γ] [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M']
  [Module A M'] [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace M'] [DiscreteTopology M'] {n : ℕ}
  (χ : Γ → ZMod n) (π : Representation A Γ M) (π' : Representation A Γ M') (P : M →+ M' →+ ZMod n)
omit [TopologicalSpace M] [DiscreteTopology M]

theorem GlobalTheory.DualSub.cupB_left (hP : ∀ g x y, P (π g x) (π' g y) = χ g * P x y) (x x' : Γ → M) (y : Γ → M') (w : M)
    (hy : Continuous y) (hy' : ∀ g h, y (g * h) = y g + π' g (y h)) (hx : ∀ g, x' g = x g + (π g w - w))
    (h : CupB χ (fun g m => π' g m) P x y) : CupB χ (fun g m => π' g m) P x' y := by sorry
