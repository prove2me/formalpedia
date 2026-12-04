-- Prove2me | Theorems.hex_e2.hex_28.Thm_PositivityTheory_Rg_Sw_Glob_Vac_vec_zero
-- name    : PositivityTheory.Rg.Sw.Glob.Vac.vec_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:10:34.468666+00:00
-- url     : https://prove2.me/theorems/e228265d-306a-5fcd-aa33-53d6a0f193c3
-- title:
--   Vac: vec zero
-- statement:
--   The Vac construction uses the vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacB.lean#L48-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacB.lean#L48-L93

import Definitions.hex_d2.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstSt
import Definitions.hex_86.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Vac.vec_zero (g : GR n) (z : ℂ) (hz : z.im ≠ 0) (v : Fin n → ℂ)
    (hv : v ᵥ* (z • (mR g).toBlocks₂₁ + (mR g).toBlocks₂₂) = 0) : v = 0 := by sorry
