-- Prove2me | Theorems.hex_e8.hex_5e.Thm_Formalism_L2_SG_Pf_CarrierSz_gridCh_len
-- name    : Formalism.L2.SG.Pf.CarrierSz.gridCh_len
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:01.308243+00:00
-- url     : https://prove2.me/theorems/e85e2a3f-e89e-5405-bc06-fb60e3b5f240
-- title:
--   Carrier Sz: grid Ch len
-- statement:
--   The Carrier Sz construction uses the grid Ch len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L50-L61

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz

theorem Formalism.L2.SG.Pf.CarrierSz.gridCh_len (c : Cfg) (l N : ℕ) (hN : 3 ≤ N) (hlen : 6 * (N : ℝ) ^ 3 + 6 * N ≤ c.Del / 2 - 5 / 2) :
    ((c.Del / 2 - c.v l) - (5 / 2 - c.v l)) / (7 * N) ≤ ((c.Del / 2 - c.v l) - (5 / 2 - c.v l)) / (6 * N) - 1 := by sorry
