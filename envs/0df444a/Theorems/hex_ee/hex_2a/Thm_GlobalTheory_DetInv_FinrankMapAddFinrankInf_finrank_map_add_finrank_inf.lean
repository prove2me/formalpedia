-- Prove2me | Theorems.hex_ee.hex_2a.Thm_GlobalTheory_DetInv_FinrankMapAddFinrankInf_finrank_map_add_finrank_inf
-- name    : GlobalTheory.DetInv.FinrankMapAddFinrankInf.finrank_map_add_finrank_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:05:05.317515+00:00
-- url     : https://prove2.me/theorems/ee2a9eec-6851-5128-be17-424f7c824a14
-- title:
--   Finrank Map Add Finrank Inf: finrank map add finrank inf
-- statement:
--   The Finrank Map Add Finrank Inf construction uses the finrank map add finrank inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieHodgeTateKernel.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieHodgeTateKernel.lean#L14-L20

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibilityStatement
import Definitions.hex_3e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieHodgeTateKernel
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.FinrankMapAddFinrankInf

theorem GlobalTheory.DetInv.FinrankMapAddFinrankInf.finrank_map_add_finrank_inf {C V V' : Type} [Field C] [AddCommGroup V] [Module C V]
    [AddCommGroup V'] [Module C V'] [FiniteDimensional C V] (f : V →ₗ[C] V') (U : Submodule C V) :
    Module.finrank C U =
      Module.finrank C ↥(LinearMap.ker f ⊓ U) + Module.finrank C (U.map f) := by sorry
