-- Prove2me | Theorems.hex_e3.hex_d1.Thm_PI_AmpOrbQuot_ndiag_term
-- name    : PI.AmpOrbQuot.ndiag_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:28.852473+00:00
-- url     : https://prove2.me/theorems/e3d1fdb3-493e-533e-8598-fe113940e78a
-- title:
--   Amp Orb Quot: ndiag term
-- statement:
--   The Amp Orb Quot construction uses the ndiag term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L108-L120

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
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
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem PI.AmpOrbQuot.ndiag_term {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hA : a.BlockTriangular (nβ k r)) (hB : b.BlockTriangular (nβ k r)) (hDa : NDiag a)
    (i j l : Fin (2 * r + k + 1)) (hij : nβ k r i = nβ k r j) (hjr : nβ k r j ≤ r) :
    a i l * b l j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i l * b l j := by sorry
