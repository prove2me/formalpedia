-- Prove2me | Theorems.hex_e4.hex_bd.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_parseval
-- name    : PositivityTheory.AdelicQuotientData.WeightCoefficients.parseval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:16.336147+00:00
-- url     : https://prove2.me/theorems/e4bd9bc5-c5cf-52b5-be7b-078c3cfaf75d
-- title:
--   Weight Coefficients: parseval
-- statement:
--   The Weight Coefficients construction uses the parseval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L165-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L165-L179

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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

theorem PositivityTheory.AdelicQuotientData.WeightCoefficients.parseval (hP0 : P0) (hP1 : P1) (hψ : StdPsi ψ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) {f φ : GA E k → ℂ}
    (hf : Pre ψ m f) (hφ : Good ψ m φ) (hφp : Pre ψ m φ) (g : GA E k) :
    HasSum (fun ξ : RowT E k m => colT ψ m f (ratGL E k (gam ξ) * g) * conj (colT ψ m φ (ratGL E k (gam ξ) * g)))
      (∫ x in vecDomain E (UnipotentBlockColumnIndex k m m), f (blkU x * g) * conj (φ (blkU x * g)) ∂vecMeasure E (UnipotentBlockColumnIndex k m m)) := by sorry
