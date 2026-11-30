-- Prove2me | Theorems.hex_e0.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intBinv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intBinv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:46:59.189364+00:00
-- url     : https://prove2.me/theorems/e0543074-5a66-59e1-a371-3b8a673c86a0
-- title:
--   Bessel Positivity: int Binv
-- statement:
--   The Bessel Positivity construction uses the int Binv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L310-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L310-L314

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intBinv (H : Hyp D) {x : Mat k r} (hx : x ∈ GV k r) :
    Integrable (fun q => bet D (x * (sP q)⁻¹)) (D.μW.prod D.μN) := by sorry
