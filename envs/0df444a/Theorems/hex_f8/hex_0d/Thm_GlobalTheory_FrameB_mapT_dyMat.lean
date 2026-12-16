-- Prove2me | Theorems.hex_f8.hex_0d.Thm_GlobalTheory_FrameB_mapT_dyMat
-- name    : GlobalTheory.FrameB.mapT_dyMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:25.976598+00:00
-- url     : https://prove2.me/theorems/f80d8507-5831-5b31-9c59-4213dfc8003e
-- title:
--   Frame B: map T dy Mat
-- statement:
--   The Frame B construction uses the map T dy Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L87-L91

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_13.hex_29.Thm_SumOrbCW_NN_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)

theorem GlobalTheory.FrameB.mapT_dyMat (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (dyMat X Kc j v s).map (mapT X Kc j W) =
      (dMat X Kc j v s * ((W v s).map (cD X Kc j) * yMat X Kc j v s)).submatrix id (Fin.castLE (NN_le X j)) := by sorry
