-- Prove2me | Theorems.hex_f4.hex_06.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_uni_inv
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.uni_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:10:32.317606+00:00
-- url     : https://prove2.me/theorems/f4064cb2-b1fd-5197-b627-b1b7a511a6da
-- title:
--   Stabilizer Index Volumes: uni inv
-- statement:
--   The Stabilizer Index Volumes construction uses the uni inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/DiagMulOfBt.lean#L25-L33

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.uni_inv {α : Type*} [LinearOrder α] {b : Fin N → α} (hb : Function.Injective b)
    {M : Matrix (Fin N) (Fin N) K} (hM : M.BlockTriangular b) (hd : ∀ i, M i i = 1)
    (hdet : IsUnit M.det) : M⁻¹.BlockTriangular b ∧ ∀ i, M⁻¹ i i = 1 := by sorry
