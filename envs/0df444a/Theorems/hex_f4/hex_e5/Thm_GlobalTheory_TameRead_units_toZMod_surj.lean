-- Prove2me | Theorems.hex_f4.hex_e5.Thm_GlobalTheory_TameRead_units_toZMod_surj
-- name    : GlobalTheory.TameRead.units_toZMod_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:57:25.293955+00:00
-- url     : https://prove2.me/theorems/f4e558d3-41a9-546b-8ae2-b6251d049acb
-- title:
--   Tame Read: units to ZMod surj
-- statement:
--   The Tame Read construction uses the units to ZMod surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTameInflationCharacterOfPadicIso.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTameInflationCharacterOfPadicIso.lean#L16-L19

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
import Definitions.hex_0c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTameInflationCharacterOfPadicIso
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys ValuativeRel Filter Topology
open GlobalTheory GlobalTheory.TameRead

theorem GlobalTheory.TameRead.units_toZMod_surj (g : ℕ) [Fact g.Prime] :
    Function.Surjective (Units.map (PadicInt.toZMod (p := g)).toMonoidHom) := by sorry
