-- Prove2me | Theorems.hex_eb.hex_ee.Thm_GlobalTheory_ToricFactor_qOk_of_auxiliary_set
-- name    : GlobalTheory.ToricFactor.qOk_of_auxiliary_set
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:30:02.867215+00:00
-- url     : https://prove2.me/theorems/ebee73ec-1bc7-5b9e-a948-8ac6d028a200
-- title:
--   Toric Factor: q Ok of auxiliary set
-- statement:
--   The Toric Factor construction uses the q Ok of auxiliary set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L189-L197

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}

theorem GlobalTheory.ToricFactor.qOk_of_auxiliary_set {i : X.Tw} {M : ℕ} {ι : Type} {P : ι → PlE D.host} {d} (hA : SlopeTestRemainingChoices X i M ∅ P d) {T : ι → Prop}
    {Q : Finset (PlE D.host)} (hQ : ∀ v, v ∈ Q ↔ ∃ q, T q ∧ Over (P q) v) : QOk X i Q := by sorry
