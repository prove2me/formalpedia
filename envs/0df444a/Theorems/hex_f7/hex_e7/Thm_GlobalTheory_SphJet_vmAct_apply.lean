-- Prove2me | Theorems.hex_f7.hex_e7.Thm_GlobalTheory_SphJet_vmAct_apply
-- name    : GlobalTheory.SphJet.vmAct_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:20.979925+00:00
-- url     : https://prove2.me/theorems/f7e7fd6a-b19a-5322-8654-bfd13a87aa7d
-- title:
--   Sph Jet: vm Act apply
-- statement:
--   The Sph Jet construction uses the vm Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L103-L105

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.SphJet.vmAct_apply (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (k : Matrix (Fin n) (Fin n) ℂ)
    (G : PiLp 2 (fun _ : Fin n × Fin n => W)) (q : Fin n × Fin n) :
    vmAct τ k G q = ∑ p : Fin n × Fin n, (k p.1 q.1 * star (k p.2 q.2)) • τ kᴴ (G p) := by sorry
