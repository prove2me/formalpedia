-- Prove2me | Theorems.hex_e5.hex_2a.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_bessel
-- name    : PositivityTheory.AdelicQuotientData.WeightCoefficients.bessel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:28.459593+00:00
-- url     : https://prove2.me/theorems/e52a2ae9-35bf-5054-be61-f2c9f541dc7a
-- title:
--   Weight Coefficients: bessel
-- statement:
--   The Weight Coefficients construction uses the bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L181-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L181-L216

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.AdelicQuotientData.WeightCoefficients.bessel (hP0 : P0) (hP1 : P1) (hψ : StdPsi ψ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) {f : GA E k → ℂ}
    (hf : Pre ψ m f) (g : GA E k) :
    ∑' ξ : RowT E k m, ‖colT ψ m f (ratGL E k (gam ξ) * g)‖ₑ ^ 2 ≤
      ∫⁻ x in vecDomain E (UnipotentBlockColumnIndex k m m), ‖f (blkU x * g)‖ₑ ^ 2 ∂vecMeasure E (UnipotentBlockColumnIndex k m m) := by sorry
