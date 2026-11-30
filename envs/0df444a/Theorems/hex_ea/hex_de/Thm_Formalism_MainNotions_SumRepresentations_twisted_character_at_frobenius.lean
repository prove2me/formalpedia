-- Prove2me | Theorems.hex_ea.hex_de.Thm_Formalism_MainNotions_SumRepresentations_twisted_character_at_frobenius
-- name    : Formalism.MainNotions.SumRepresentations.twisted_character_at_frobenius
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:20:10.369992+00:00
-- url     : https://prove2.me/theorems/eadea5a4-870d-5dc4-a187-116fe0c3821d
-- title:
--   Sum Representations: twisted character at frobenius
-- statement:
--   The Sum Representations construction uses the twisted character at frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1430-L1442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1430-L1442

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

theorem Formalism.MainNotions.SumRepresentations.twisted_character_at_frobenius (w : PlE H) (hw : w ∉ placesOver H.E (N.l i)) (e : ℤ) :
    ((At.chiEpsBar N i e (N.gam0 i w) : (IsLocalRing.ResidueField (N.O i))ˣ) :
      IsLocalRing.ResidueField (N.O i)) = (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)))⁻¹ := by sorry
