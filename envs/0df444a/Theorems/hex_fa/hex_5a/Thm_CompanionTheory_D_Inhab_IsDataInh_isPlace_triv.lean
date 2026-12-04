-- Prove2me | Theorems.hex_fa.hex_5a.Thm_CompanionTheory_D_Inhab_IsDataInh_isPlace_triv
-- name    : CompanionTheory.D.Inhab.IsDataInh.isPlace_triv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:59.959695+00:00
-- url     : https://prove2.me/theorems/fa5af354-d484-5e34-9844-402a11c69b88
-- title:
--   Is Data Inh: is Place triv
-- statement:
--   The Is Data Inh construction uses the is Place triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/IsData.lean#L94-L99

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem CompanionTheory.D.Inhab.IsDataInh.isPlace_triv (P : M.Par) (hk : 1 ≤ P.k) (hT : P.T = 1) (hT' : P.T' = 1) (huu : P.u' = P.u)
    (hu : ∀ i ∈ Finset.Icc 1 P.k, P.u i = uTriv P.k i) :
    IsPlace P (z0 P.k P.r) (z0 P.k P.r) (π0 P.k P.r) (π0 P.k P.r) := by sorry
