-- Prove2me | Theorems.hex_e8.hex_17.Thm_GlobalTheory_LocElem_isOpen_integers
-- name    : GlobalTheory.LocElem.isOpen_integers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:35.538195+00:00
-- url     : https://prove2.me/theorems/e8173040-87dc-5727-9653-856548d5e346
-- title:
--   Loc Elem: is Open integers
-- statement:
--   The Loc Elem construction uses the is Open integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCohomologySevenElementaryFacts.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCohomologySevenElementaryFacts.lean#L150-L152

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_9e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRing
import Definitions.hex_d2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCohomologySevenElementaryFacts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_13.Thm_GlobalTheory_LocalIntegers_isOpen_integers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT NumberField IsDedekindDomain ReciprocityTheory.Gal ReciprocityTheory.ChartRestriction.T2
open GlobalTheory GlobalTheory.LocElem

theorem GlobalTheory.LocElem.isOpen_integers {l : ℕ} [Fact l.Prime] (LL : Formalism.BasicNotions.Loc.FinExt l) :
    IsOpen (Set.range (algebraMap ↥(Formalism.BasicNotions.Loc.OL LL) ↥LL.1)) := by sorry
