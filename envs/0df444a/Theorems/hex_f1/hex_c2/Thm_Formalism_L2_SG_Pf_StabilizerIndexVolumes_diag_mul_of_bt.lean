-- Prove2me | Theorems.hex_f1.hex_c2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_diag_mul_of_bt
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.diag_mul_of_bt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:36:09.387638+00:00
-- url     : https://prove2.me/theorems/f1c2eaf6-2f51-510f-990e-88cb6cce5235
-- title:
--   Stabilizer Index Volumes: diag mul of bt
-- statement:
--   The Stabilizer Index Volumes construction uses the diag mul of bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L14-L23

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.diag_mul_of_bt {α : Type*} [LinearOrder α] {b : Fin N → α} (hb : Function.Injective b)
    {A B : Matrix (Fin N) (Fin N) K} (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (i : Fin N) :
    (A * B) i i = A i i * B i i := by sorry
