-- Prove2me | Theorems.hex_f3.hex_56.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:14:06.368487+00:00
-- url     : https://prove2.me/theorems/f356d293-5666-5565-86d8-210a77fbea8a
-- title:
--   P2 M Formalism Main Notions Column Systems Pf pol X  bf3fb717092a: P2 M Formalism Main Notions Column Systems Pf pol X  bf3fb717092a
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf pol X  bf3fb717092a construction uses the P2 M Formalism Main Notions Column Systems Pf pol X  bf3fb717092a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L50-L57

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a [DecidableEq ι] [Nontrivial K] (a : ι) (c : Fin n) :
    (X (a, c) : MvPolynomial (ι × Fin n) K) ∈ Pol K n (fun i => if i = a then 1 else 0) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«pol_X'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a
