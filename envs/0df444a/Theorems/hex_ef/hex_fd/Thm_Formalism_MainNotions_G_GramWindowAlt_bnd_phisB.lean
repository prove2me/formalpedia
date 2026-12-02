-- Prove2me | Theorems.hex_ef.hex_fd.Thm_Formalism_MainNotions_G_GramWindowAlt_bnd_phisB
-- name    : Formalism.MainNotions.G.GramWindowAlt.bnd_phisB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:28:04.673988+00:00
-- url     : https://prove2.me/theorems/effdf548-5503-5c2c-b21a-51eabed07f1d
-- title:
--   Gram Window Alt: bnd phis B
-- statement:
--   The Gram Window Alt construction uses the bnd phis B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/WinLvl.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/WinLvl.lean#L14-L42

import Definitions.hex_0f.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LettersAtUPos
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality Formalism.MainNotions.G.SymmetricFormBlocks
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.GramWindowAlt.bnd_phisB (hB : G.BlockOK) (A : ℕ) (hdeg : ∀ x, G.LL.deg x ≤ 2 * A) (hz : ∀ i, G.T.z i ≤ 2 * A)
    (j : Fin G.T.t → ℕ) (jp : ℕ) (u : MvPolynomial (M.BVar N r G.T.t) ℚ_[p]) (hu : Bnd 1 u) :
    Bnd ((p : ℝ) ^ (G.T.t * ((r + 1) * lgN p A r))) (phisB p (r := r) G j jp u) := by sorry
