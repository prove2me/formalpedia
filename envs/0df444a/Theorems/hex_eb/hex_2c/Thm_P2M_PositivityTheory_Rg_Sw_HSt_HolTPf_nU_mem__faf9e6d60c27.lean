-- Prove2me | Theorems.hex_eb.hex_2c.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:03.730142+00:00
-- url     : https://prove2.me/theorems/eb2c5576-523a-5835-b0e5-44e76709ad4c
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf n U mem  faf9e6d60c27: P2 M Positivity Theory Rg Sw HSt Hol TPf n U mem  faf9e6d60c27
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf n U mem  faf9e6d60c27 construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf n U mem  faf9e6d60c27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L14-L15

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27 {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) : ∃ x : GR n, mR x = nU h := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«nU_mem'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_nU_mem__faf9e6d60c27
