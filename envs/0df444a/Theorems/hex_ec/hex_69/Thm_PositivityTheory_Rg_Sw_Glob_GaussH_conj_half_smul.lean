-- Prove2me | Theorems.hex_ec.hex_69.Thm_PositivityTheory_Rg_Sw_Glob_GaussH_conj_half_smul
-- name    : PositivityTheory.Rg.Sw.Glob.GaussH.conj_half_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:46.973801+00:00
-- url     : https://prove2.me/theorems/ec69f494-dc49-5379-811f-1b78e2f1f5ab
-- title:
--   Gauss H: conj half smul
-- statement:
--   The Gauss H construction uses the conj half smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussG.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussG.lean#L12-L15

import Definitions.hex_b0.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussF
import Definitions.hex_e7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GaussH.conj_half_smul (Z : Matrix (Fin n) (Fin n) ℂ) : ((1 / 2 : ℂ) • (Z + Zᴴ))ᴴ = (1 / 2 : ℂ) • (Z + Zᴴ) := by sorry
