-- Prove2me | Theorems.hex_f6.hex_6e.Thm_Formalism_MainNotions_BesselShellMomentBounds_mulOp_list
-- name    : Formalism.MainNotions.BesselShellMomentBounds.mulOp_list
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:57:46.467018+00:00
-- url     : https://prove2.me/theorems/f66ef7f1-182b-5847-a2a9-3cc7dd499095
-- title:
--   Bessel Shell Moment Bounds: mul Op list
-- statement:
--   The Bessel Shell Moment Bounds construction uses the mul Op list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1155-L1162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1155-L1162

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.mulOp_list {X W ι : Type} [AddCommGroup W] [Module ℂ W] (φ : ι → X → ℂ) (al : List ι) (F : X → W) (q : X) :
    (al.map fun l => mulOp (W := W) (φ l)).prod F q = (al.map fun l => φ l q).prod • F q := by sorry
