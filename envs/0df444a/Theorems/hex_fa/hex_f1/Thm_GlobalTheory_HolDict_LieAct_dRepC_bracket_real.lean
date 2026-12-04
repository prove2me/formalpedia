-- Prove2me | Theorems.hex_fa.hex_f1.Thm_GlobalTheory_HolDict_LieAct_dRepC_bracket_real
-- name    : GlobalTheory.HolDict.LieAct.dRepC_bracket_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:52:48.508699+00:00
-- url     : https://prove2.me/theorems/faf16e00-9b93-559f-a642-1274f3498177
-- title:
--   Lie Act: d Rep C bracket real
-- statement:
--   The Lie Act construction uses the d Rep C bracket real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L145-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean#L145-L179

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.LieAct
open Matrix Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.HolDict
open scoped InnerProductSpace ContDiff Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {G : Mt n} {π : Mt n → (H →L[ℂ] H)}

theorem GlobalTheory.HolDict.LieAct.dRepC_bracket_real (hh : G.IsHermitian) (hd : G.det ≠ 0) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π) {v : H}
    (hv : v ∈ SmVec.smSub G π) {X Y : Mt n} (hX : X ∈ SmVec.lieG G) (hY : Y ∈ SmVec.lieG G) :
    dRepC G π (Y * X - X * Y) v = dRep π Y (dRep π X v) - dRep π X (dRep π Y v) := by sorry
