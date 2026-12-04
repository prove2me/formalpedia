-- Prove2me | Theorems.hex_f0.hex_f1.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_levi__7b86a1e65a9d
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_levi__7b86a1e65a9d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:43.366023+00:00
-- url     : https://prove2.me/theorems/f0f135f8-17a5-5320-a97f-abdebffba5e5
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf z Of levi  7b86a1e65a9d: P2 M Positivity Theory Rg Sw HSt Hol TPf z Of levi  7b86a1e65a9d
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf z Of levi  7b86a1e65a9d construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf z Of levi  7b86a1e65a9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L72-L84

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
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
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_levi__7b86a1e65a9d (a a' : Matrix (Fin n) (Fin n) ℂ) (x y : GR n) (hx : mR x = fromBlocks a 0 0 a') :
    zOf (x * y) = a * zOf y * aᴴ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«zOf_levi'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_levi__7b86a1e65a9d
