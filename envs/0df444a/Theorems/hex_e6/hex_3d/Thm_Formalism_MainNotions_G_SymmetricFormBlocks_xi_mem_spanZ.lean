-- Prove2me | Theorems.hex_e6.hex_3d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_xi_mem_spanZ
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.xi_mem_spanZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:15:30.566277+00:00
-- url     : https://prove2.me/theorems/e63d14d4-c30e-547e-a6eb-8bb598b23729
-- title:
--   Symmetric Form Blocks: xi mem span Z
-- statement:
--   The Symmetric Form Blocks construction uses the xi mem span Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestLjjFinProved.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestLjjFinProved.lean#L42-L59

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_06.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankLjjSpan
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_f4.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestLjjFinProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.xi_mem_spanZ (n : ℕ) (g : MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p])
    (hg : g ∈ Formalism.GM.M.XiPolZ p N r G.T.t n) :
    g ∈ Submodule.span ℤ_[p] ((fun m => (monomial m (1 : ℚ_[p]))) '' (xiMons (r := r) G n : Set _)) := by sorry
