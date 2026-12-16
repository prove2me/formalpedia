-- Prove2me | Theorems.hex_db.hex_92.Thm_GlobalTheory_FrameB_thU_det_Yt
-- name    : GlobalTheory.FrameB.thU_det_Yt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:13.844215+00:00
-- url     : https://prove2.me/theorems/db92f723-6bbb-53c3-aa8a-fb986420d79d
-- title:
--   Frame B: th U det Yt
-- statement:
--   The Frame B construction uses the th U det Yt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L231-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L231-L236

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}

theorem GlobalTheory.FrameB.thU_det_Yt (h : FrRel X Kc j U W κ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) :
    thU X Kc j U (YtMat X Kc j v s).det = cD X Kc j (κ v s ^ NN X.G.P.m X.t j) * mapT X Kc j W (YtMat X Kc j v s).det := by sorry
