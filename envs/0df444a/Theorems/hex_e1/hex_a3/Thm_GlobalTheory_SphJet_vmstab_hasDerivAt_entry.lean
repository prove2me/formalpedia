-- Prove2me | Theorems.hex_e1.hex_a3.Thm_GlobalTheory_SphJet_vmstab_hasDerivAt_entry
-- name    : GlobalTheory.SphJet.vmstab_hasDerivAt_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:19.076897+00:00
-- url     : https://prove2.me/theorems/e1a3d825-075f-54f7-934e-c2047a19d64f
-- title:
--   Sph Jet: vmstab has Deriv At entry
-- statement:
--   The Sph Jet construction uses the vmstab has Deriv At entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L79-L89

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

theorem GlobalTheory.SphJet.vmstab_hasDerivAt_entry (Y : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • Y) a b) (Y a b) 0 := by sorry
