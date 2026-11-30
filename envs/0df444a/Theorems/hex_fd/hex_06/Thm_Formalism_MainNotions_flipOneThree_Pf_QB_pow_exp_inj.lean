-- Prove2me | Theorems.hex_fd.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_pow_exp_inj
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.pow_exp_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:57:08.226253+00:00
-- url     : https://prove2.me/theorems/fd061d53-91e0-5b87-a265-cf40d0cbd3f4
-- title:
--   QB: pow exp inj
-- statement:
--   The QB construction uses the pow exp inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L102-L112

import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.QB.pow_exp_inj {K : Type} [Field K] [Infinite K] (a b : ℕ) (h : ∀ c : K, c ≠ 0 → c ^ a = c ^ b) : a = b := by sorry
