-- Prove2me | Theorems.hex_fe.hex_89.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_discRd_of
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyMS.discRd_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:31:54.359159+00:00
-- url     : https://prove2.me/theorems/fe89c0b6-ebca-5a5c-8148-fc2713637584
-- title:
--   Energy MS: disc Rd of
-- statement:
--   The Energy MS construction uses the disc Rd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyMSLeaf.lean#L74-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyMSLeaf.lean#L74-L92

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.Carrier.EnergyMS.discRd_of (hE : DiscEF) (hd : DegE) : DiscRd := by sorry
