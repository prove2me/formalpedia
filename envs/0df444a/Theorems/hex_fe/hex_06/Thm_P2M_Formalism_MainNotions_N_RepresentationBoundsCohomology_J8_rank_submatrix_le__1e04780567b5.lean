-- Prove2me | Theorems.hex_fe.hex_06.Thm_P2M_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_rank_submatrix_le__1e04780567b5
-- name    : P2M_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_rank_submatrix_le__1e04780567b5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:37.368084+00:00
-- url     : https://prove2.me/theorems/fe06ab5f-a7bb-56ba-b10b-46881cc43a92
-- title:
--   P2 M Formalism Main Notions N Representation Bounds Cohomology J8 rank submatrix le  1e04780567b5: P2 M Formalism Main Notions N Representation Bounds Cohomology J8 rank submatrix le  1e04780567b5
-- statement:
--   The P2 M Formalism Main Notions N Representation Bounds Cohomology J8 rank submatrix le  1e04780567b5 construction uses the P2 M Formalism Main Notions N Representation Bounds Cohomology J8 rank submatrix le  1e04780567b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignOfAdmittedObjects.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignOfAdmittedObjects.lean#L14-L16

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology

theorem P2M_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_rank_submatrix_le__1e04780567b5 {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix n n K) (f g : m → n) : (M.submatrix f g).rank ≤ M.rank := by sorry

alias «Formalism».«MainNotions».«N».«RepresentationBoundsCohomology».«J8».«rank_submatrix_le'» := P2M_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_rank_submatrix_le__1e04780567b5
