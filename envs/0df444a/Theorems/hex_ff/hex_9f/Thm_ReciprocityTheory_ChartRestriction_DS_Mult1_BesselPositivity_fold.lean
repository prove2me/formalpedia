-- Prove2me | Theorems.hex_ff.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_fold
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fold
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:25.438838+00:00
-- url     : https://prove2.me/theorems/ff9fde7d-72b4-5025-9be5-cce6b262a8f6
-- title:
--   Bessel Positivity: fold
-- statement:
--   The Bessel Positivity construction uses the fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L329-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L329-L371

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fold (H : Hyp D) {φ : Mat k r → ℂ} (hφ : Integrable (fun g : Mt k r => φ (Matrix.of g)) D.μG) :
    ∫ g, φ (Matrix.of g) ∂D.μG =
      ∫ g, (bet D (Matrix.of g) : ℂ) * ∫ q, φ (Matrix.of g * sP q) ∂(D.μW.prod D.μN) ∂D.μG := by sorry
