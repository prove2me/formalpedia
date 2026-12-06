-- Prove2me | Theorems.hex_f9.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd
-- name    : P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:58.734076+00:00
-- url     : https://prove2.me/theorems/f9c856c9-c3e1-5f29-95a5-097500186598
-- title:
--   P2 M Global Theory Companion Theory GE pullback ideal Pow  comp eq zero 628ad038e2fd: P2 M Global Theory Companion Theory GE pullback ideal Pow  comp eq zero 628ad038e2fd
-- statement:
--   The P2 M Global Theory Companion Theory GE pullback ideal Pow  comp eq zero 628ad038e2fd construction uses the P2 M Global Theory Companion Theory GE pullback ideal Pow  comp eq zero 628ad038e2fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L76-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemPullback.lean#L76-L110

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

theorem P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X)
    (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A))) (E : X.Modules) (n : ℕ)
    {T : Subobject ((Scheme.Modules.pullback φ).obj E)}
    (hT : powSub I ((Scheme.Modules.pullback φ).obj E) n ≤ T) :
    (Scheme.Modules.pullback φ).map (idealPowι I E n) ≫ cokernel.π T.arrow = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«pullback_idealPowι_comp_eq_zero» := P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd
