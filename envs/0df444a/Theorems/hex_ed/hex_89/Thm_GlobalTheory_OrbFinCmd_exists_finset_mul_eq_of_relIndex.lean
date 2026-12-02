-- Prove2me | Theorems.hex_ed.hex_89.Thm_GlobalTheory_OrbFinCmd_exists_finset_mul_eq_of_relIndex
-- name    : GlobalTheory.OrbFinCmd.exists_finset_mul_eq_of_relIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:25:28.579132+00:00
-- url     : https://prove2.me/theorems/ed89da2b-0ca4-5778-9b15-7cdc54ba38c0
-- title:
--   Orb Fin Cmd: exists finset mul eq of rel Index
-- statement:
--   The Orb Fin Cmd construction uses the exists finset mul eq of rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLeftCosetRepresentatives.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLeftCosetRepresentatives.lean#L11-L31

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_54.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement
import Definitions.hex_ac.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentatives
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinCmd

theorem GlobalTheory.OrbFinCmd.exists_finset_mul_eq_of_relIndex {H : Type} [Group H] (K : Subgroup H) (s : H)
    (h : (K.map (MulAut.conj s).toMonoidHom).relIndex K ≠ 0) :
    ∃ S : Finset H, ∀ k ∈ K, ∃ s' ∈ S, ∃ k' ∈ K, k * s = s' * k' := by sorry
