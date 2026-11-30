-- Prove2me | Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_TheoremBConstants_prod_one_add_pow
-- name    : Formalism.MainNotions.TheoremBConstants.prod_one_add_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:49:32.732133+00:00
-- url     : https://prove2.me/theorems/dfd72397-1192-536d-ab35-8b3a4428a88d
-- title:
--   Theorem BConstants: prod one add pow
-- statement:
--   The Theorem BConstants construction uses the prod one add pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L196-L204

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds

theorem Formalism.MainNotions.TheoremBConstants.prod_one_add_pow {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] (x : ι → R) (N : ι → ℕ) :
    ∏ l, (1 + x l) ^ N l =
      ∑ κ ∈ Fintype.piFinset (fun l => Finset.range (N l + 1)), ∏ l, ((N l).choose (κ l) : R) * x l ^ κ l := by sorry
