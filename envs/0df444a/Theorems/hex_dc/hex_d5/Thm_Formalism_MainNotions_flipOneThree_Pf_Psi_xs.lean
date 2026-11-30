-- Prove2me | Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_flipOneThree_Pf_Psi_xs
-- name    : Formalism.MainNotions.flipOneThree.Pf.Psi_xs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:26.345133+00:00
-- url     : https://prove2.me/theorems/dcd5e851-5863-5d32-8ce9-60b877686e49
-- title:
--   Pf: Psi xs
-- statement:
--   The Pf construction uses the Psi xs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L20-L24

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial
variable (K : Type) [Field K] (m : ℕ)

theorem Formalism.MainNotions.flipOneThree.Pf.Psi_xs (f : MvPolynomial (Fin (m + 1)) K) :
    PsiXY K m (rename Sum.inl f) = blockEmb K true (rename (fun i => (i, (0 : Fin (m + 1)))) f) := by sorry
