-- Prove2me | Theorems.hex_f0.hex_3c.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_mR_inv
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.mR_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:55:25.15951+00:00
-- url     : https://prove2.me/theorems/f03c5611-e857-5777-8af8-163567502368
-- title:
--   Dense P: m R inv
-- statement:
--   The Dense P construction uses the m R inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L16-L18

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_88.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.mR_inv (x : GR n) : mR x⁻¹ = (mR x)⁻¹ := by sorry
