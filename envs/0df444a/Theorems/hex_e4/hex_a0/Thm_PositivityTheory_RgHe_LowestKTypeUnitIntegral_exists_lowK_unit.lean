-- Prove2me | Theorems.hex_e4.hex_a0.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_exists_lowK_unit
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.exists_lowK_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:12:43.940481+00:00
-- url     : https://prove2.me/theorems/e4a016f6-d9da-5048-a560-6892c55dffb7
-- title:
--   Lowest KType Unit Integral: exists low K unit
-- statement:
--   The Lowest KType Unit Integral construction uses the exists low K unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/OfIntegralHolds.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/OfIntegralHolds.lean#L17-L24

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.exists_lowK_unit {m : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {σ : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)} (hσ : IsDS ε lam σ) :
    ∃ v ∈ lowKSub ε lam σ, ‖v‖ = 1 := by sorry
