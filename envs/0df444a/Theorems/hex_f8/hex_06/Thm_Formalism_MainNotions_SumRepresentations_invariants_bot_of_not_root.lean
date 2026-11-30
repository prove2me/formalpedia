-- Prove2me | Theorems.hex_f8.hex_06.Thm_Formalism_MainNotions_SumRepresentations_invariants_bot_of_not_root
-- name    : Formalism.MainNotions.SumRepresentations.invariants_bot_of_not_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:34.769804+00:00
-- url     : https://prove2.me/theorems/f8062e1e-2e84-57d7-bbd0-fb285a8fdff6
-- title:
--   Sum Representations: invariants bot of not root
-- statement:
--   The Sum Representations construction uses the invariants bot of not root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1444-L1469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1444-L1469

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}

theorem Formalism.MainNotions.SumRepresentations.invariants_bot_of_not_root (rb : G H.E N.Om →* GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) (w : PlE H)
    (hw : w ∉ placesOver H.E (N.l i))
    (hnr : ¬ (((rb (N.gam0 i w) : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly).IsRoot
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)))) (e : ℤ) :
    H0 ((Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (At.chiEpsBar N i e)).comp
      (Dec (F := H.E) (N.plOm.1 w)).subtype) = ⊥ := by sorry
