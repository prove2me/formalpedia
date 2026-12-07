-- Prove2me | Theorems.hex_fa.hex_c5.Thm_GlobalTheory_T_infinitely_many_split_places
-- name    : GlobalTheory.T.infinitely_many_split_places
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:23:17.931203+00:00
-- url     : https://prove2.me/theorems/fac54ec2-62ec-5ae4-85b8-255628e3334d
-- title:
--   T: infinitely many split places
-- statement:
--   The T construction uses the infinitely many split places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfinitelyManySplitPlacesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfinitelyManySplitPlacesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlaces
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlacesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.infinitely_many_split_places : ∀ D : D7, {v : Pl D | ∃ (e : AE D) (ε : AF D.host.F), IsSplitIdem D e ∧ IsPlaceIdem D v ε ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε}.Infinite := by sorry
