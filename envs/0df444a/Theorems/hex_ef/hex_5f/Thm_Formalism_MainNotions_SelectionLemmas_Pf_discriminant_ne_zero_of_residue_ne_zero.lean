-- Prove2me | Theorems.hex_ef.hex_5f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_discriminant_ne_zero_of_residue_ne_zero
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.discriminant_ne_zero_of_residue_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:44:02.829596+00:00
-- url     : https://prove2.me/theorems/ef5f7e4e-e5fe-5a1d-896f-78447eeb31eb
-- title:
--   Pf: discriminant ne zero of residue ne zero
-- statement:
--   The Pf construction uses the discriminant ne zero of residue ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNeZeroOfResidueNeZero.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNeZeroOfResidueNeZero.lean#L51-L53

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.discriminant_ne_zero_of_residue_ne_zero (h : DiscriminantNonzeroModUniformiser) : DiscriminantNeZero := by sorry
