-- Prove2me | Theorems.hex_dd.hex_4f.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_decompSimpleF
-- name    : Formalism.L2.SG.Pf.PointMatrixPhases.decompSimpleF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:44:17.913566+00:00
-- url     : https://prove2.me/theorems/dd4f8d54-6a27-546c-958d-1c757b4b9781
-- title:
--   Point Matrix Phases: decomp Simple F
-- statement:
--   The Point Matrix Phases construction uses the decomp Simple F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L224-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L224-L231

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.PointMatrixPhases.decompSimpleF (p : Point K N) {L U L' U' : Matrix (Fin N) (Fin N) K} (hL : IsLoUni L) (hU : IsUpUni U)
    (hL' : IsLoUni L') (hU' : IsUpUni U') (e : L * ptMat p * U = L' * ptMat p * U') :
    sgLoF L + sgUpF U = sgLoF L' + sgUpF U' := by sorry
