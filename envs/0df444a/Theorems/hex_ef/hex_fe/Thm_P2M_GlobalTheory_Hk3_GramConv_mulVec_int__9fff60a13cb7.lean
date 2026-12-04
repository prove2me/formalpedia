-- Prove2me | Theorems.hex_ef.hex_fe.Thm_P2M_GlobalTheory_Hk3_GramConv_mulVec_int__9fff60a13cb7
-- name    : P2M_GlobalTheory_Hk3_GramConv_mulVec_int__9fff60a13cb7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:49.365421+00:00
-- url     : https://prove2.me/theorems/effe95bb-dd46-5f86-8096-287b18609cc6
-- title:
--   P2 M Global Theory Hk3 Gram Conv mul Vec int  9fff60a13cb7: P2 M Global Theory Hk3 Gram Conv mul Vec int  9fff60a13cb7
-- statement:
--   The P2 M Global Theory Hk3 Gram Conv mul Vec int  9fff60a13cb7 construction uses the P2 M Global Theory Hk3 Gram Conv mul Vec int  9fff60a13cb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L50-L53

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassEqOfSigmaHermitianFormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramConv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_Hk3_GramConv_mulVec_int__9fff60a13cb7 {a b : ℕ} {A : Matrix (Fin a) (Fin b) L} (hA : ∀ i j, A i j ∈ Formalism.UG.intL L) {w : Fin b → L}
    (hw : ∀ j, w j ∈ Formalism.UG.intL L) (i : Fin a) : (A *ᵥ w) i ∈ Formalism.UG.intL L := by sorry

alias «GlobalTheory».«Hk3».«GramConv».«mulVec_int'» := P2M_GlobalTheory_Hk3_GramConv_mulVec_int__9fff60a13cb7
