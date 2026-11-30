-- Prove2me | Theorems.hex_f6.hex_fe.Thm_Formalism_MainNotions_flipOneThree_Pf_tiePsi_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.tiePsi_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:29.551072+00:00
-- url     : https://prove2.me/theorems/f6fea83b-3921-574f-89b5-62aa3f9e19ae
-- title:
--   Pf: tie Psi of
-- statement:
--   The Pf construction uses the tie Psi of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfWtPQCast.lean#L133-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfWtPQCast.lean#L133-L147

import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.tiePsi_of (D : Formalism.BasicNotions.D7) (h1 : ExplicitMapInjective) (h2 : ExplicitMapOntoTwoLetters) (h5 : TwoLetterLatticeGaussInverse) (hCO : CartanOnto)
    (h3 : Formalism.MainNotions.ColumnSystems.adm3 D) : TiePsi := by sorry
