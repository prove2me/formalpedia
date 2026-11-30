-- Prove2me | Theorems.hex_fa.hex_63.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valuation_lowest_degree_map_fraction_field
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.valuation_lowest_degree_map_fraction_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:07.928811+00:00
-- url     : https://prove2.me/theorems/fa633b37-d4b3-53a9-98ba-fbf91f6b6c3a
-- title:
--   Standard Monomial Space: valuation lowest degree map fraction field
-- statement:
--   The Standard Monomial Space construction uses the valuation lowest degree map fraction field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L348-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L348-L352

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.valuation_lowest_degree_map_fraction_field (O : Type) [CommRing O] [IsDomain O] (ι : Type) (n : ℕ) [NeZero n] (LL : Letters ι)
    (S : Set ι) (A : MvPolynomial (ι × Fin n) O) :
    valS LL S (MvPolynomial.map (algebraMap O (KK O)) A) = valS LL S A ∧
      lam1S LL S (MvPolynomial.map (algebraMap O (KK O)) A) = lam1S LL S A := by sorry
