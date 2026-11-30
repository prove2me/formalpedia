-- Prove2me | Theorems.hex_ea.hex_4c.Thm_Formalism_MainNotions_ColumnSystems_Pf_aeval_mem_sub
-- name    : Formalism.MainNotions.ColumnSystems.Pf.aeval_mem_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:52.160564+00:00
-- url     : https://prove2.me/theorems/ea4c45c0-c454-50ed-8d8f-43e36591be37
-- title:
--   Pf: aeval mem sub
-- statement:
--   The Pf construction uses the aeval mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L179-L184

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.aeval_mem_sub {τ : Type} (S : Subalgebra K (MvPolynomial σ K)) (f : τ → MvPolynomial σ K) (hf : ∀ v, f v ∈ S)
    (u : MvPolynomial τ K) : aeval f u ∈ S := by sorry
