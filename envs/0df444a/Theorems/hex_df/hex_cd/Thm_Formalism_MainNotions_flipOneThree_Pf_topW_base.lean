-- Prove2me | Theorems.hex_df.hex_cd.Thm_Formalism_MainNotions_flipOneThree_Pf_topW_base
-- name    : Formalism.MainNotions.flipOneThree.Pf.topW_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:27.61486+00:00
-- url     : https://prove2.me/theorems/dfcd1e90-a2c3-5251-b50c-c38678288715
-- title:
--   Pf: top W base
-- statement:
--   The Pf construction uses the top W base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L159-L166

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.topW_base {n' m : ℕ} {TT : Finset (Fin n')} {aw bw : Fin n' → ℤ} {c : ℕ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} (h : IsBaseWeight TT aw bw c lam0) :
    IsBaseWeight TT aw bw c (topW TT lam0) := by sorry
