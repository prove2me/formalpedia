-- Prove2me | Theorems.hex_e5.hex_94.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_prod_Icc_range
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyCV.prod_Icc_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:23.984316+00:00
-- url     : https://prove2.me/theorems/e594c992-a9a3-5834-b9f8-83e5117c7059
-- title:
--   Energy CV: prod Icc range
-- statement:
--   The Energy CV construction uses the prod Icc range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L18-L31

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.EnergyCV.prod_Icc_range (x : ℕ → ℝ) : ∀ n : ℕ,
    ∏ l ∈ Finset.Icc 1 n, ∏ i ∈ Finset.range l, x i = ∏ i ∈ Finset.range n, x i ^ (n - i)
  := by sorry
