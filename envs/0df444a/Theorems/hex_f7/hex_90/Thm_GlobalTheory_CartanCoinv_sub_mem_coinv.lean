-- Prove2me | Theorems.hex_f7.hex_90.Thm_GlobalTheory_CartanCoinv_sub_mem_coinv
-- name    : GlobalTheory.CartanCoinv.sub_mem_coinv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:54.088416+00:00
-- url     : https://prove2.me/theorems/f790a1b6-c713-4f38-b235-c031fc4ae148
-- title:
--   Cartan Coinv: sub mem coinv
-- statement:
--   The Cartan Coinv construction uses the sub mem coinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TranslateMemTwistedJacquetKernelRamified.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TranslateMemTwistedJacquetKernelRamified.lean#L16-L17

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_1e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TranslateMemTwistedJacquetKernelRamified
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CartanCoinv
open GlobalTheory.PRep
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)

theorem GlobalTheory.CartanCoinv.sub_mem_coinv {k : G} (hk : k ∈ K) (v : V) : ρ k v - v ∈ twKer ρ K 1 := by sorry
