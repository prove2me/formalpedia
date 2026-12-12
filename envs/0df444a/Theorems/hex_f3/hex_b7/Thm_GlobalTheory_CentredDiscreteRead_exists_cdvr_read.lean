-- Prove2me | Theorems.hex_f3.hex_b7.Thm_GlobalTheory_CentredDiscreteRead_exists_cdvr_read
-- name    : GlobalTheory.CentredDiscreteRead.exists_cdvr_read
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T22:17:29.583439+00:00
-- url     : https://prove2.me/theorems/f3b7cc93-e634-5c93-b571-6c053b69d78b
-- title:
--   Centred Discrete Read: exists cdvr read
-- statement:
--   The Centred Discrete Read construction uses the exists cdvr read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDVRReadingCentredValuation.lean#L194-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDVRReadingCentredValuation.lean#L194-L260

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Definitions.hex_ce.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRReadingCentredValuation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
noncomputable section
open GlobalTheory GlobalTheory.CentredDiscreteRead
open IsLocalRing

theorem GlobalTheory.CentredDiscreteRead.exists_cdvr_read :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R]
      (ν : Valuation R (WithZero (Multiplicative ℤ))), (∀ a, ν a ≤ 1) →
      (∀ a ∈ IsLocalRing.maximalIdeal R, ν a < 1) → (∀ a, ν a = 0 → a = 0) →
      ∃ (T : Formalism.L2.Pj.CDVR) (g : R →+* T.V) (ρ : ℝ), 0 < ρ ∧ Function.Injective g ∧
        (∀ a ∈ IsLocalRing.maximalIdeal R, g a ∈ IsLocalRing.maximalIdeal T.V) ∧
        ∀ a, ν a ≠ 0 → -((WithZero.log (ν a) : ℤ) : ℝ) =
          ρ * (Formalism.L2.Pj.vV T.V (algebraMap T.V T.Fr (g a)) : ℝ) := by sorry
