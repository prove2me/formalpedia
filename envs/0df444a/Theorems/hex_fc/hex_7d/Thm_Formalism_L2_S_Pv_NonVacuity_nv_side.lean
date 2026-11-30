-- Prove2me | Theorems.hex_fc.hex_7d.Thm_Formalism_L2_S_Pv_NonVacuity_nv_side
-- name    : Formalism.L2.S.Pv.NonVacuity.nv_side
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:19:28.700139+00:00
-- url     : https://prove2.me/theorems/fc7d88b9-c454-5465-92fa-08fb746447e9
-- title:
--   Non Vacuity: nv side
-- statement:
--   The Non Vacuity construction uses the nv side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HzOfInWb.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HzOfInWb.lean#L21-L44

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_3b.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HzOfInWb
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.NonVacuity
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S
variable [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]

theorem Formalism.L2.S.Pv.NonVacuity.nv_side {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCl : 1 ≤ Cl) (τ : D.what₂.Tau) (u : D.what₂.Word) {z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ}
    (hz : inWb D.R.k D.R.rS z) (hT : 0 < Tz D.R.k D.R.rS z) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : MatKR D.R.k D.R.rS → (H →L[ℂ] H)}
    (hσ : IsDSHpk D.R.k D.R.rS (epsSH D.R) (lamD D τ) σ) {Vp : Type} [NormedAddCommGroup Vp]
    [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp] {π : MatKR D.R.k D.R.rS → (Vp →L[ℂ] Vp)}
    (hπ : IsColsType D u τ z π) {w0 : H} (hw0 : IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamD D τ) σ w0)
    {μW μN : Measure (Mt D.R.k D.R.rS)} (hW : IsHaarOn (UWset D.R.k D.R.rS z) μW)
    (hN : IsHaarOn (Nset D.R.k D.R.rS) μN) :
    ∃ x ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σ w0, ∃ y ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σ w0,
      Formalism.FourierDecayAlt.ThreeDimData.be z (((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)) π σ μW μN x y ≠ 0 := by sorry
