-- Prove2me | Theorems.hex_f8.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_xiMon_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.xiMon_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:11:12.519928+00:00
-- url     : https://prove2.me/theorems/f8170576-2b44-52c6-8b26-da62716c0106
-- title:
--   Pf: xi Mon prod
-- statement:
--   The Pf construction uses the xi Mon prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean#L74-L76

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)

theorem Formalism.MainNotions.ColumnSystems.Pf.xiMon_prod (K : Type) [CommRing K] (N r t : ℕ) (β : Fin r → ℕ) :
    xiMon K N r t β = ∏ c, X (xiVar N r t c) ^ β c := by sorry
