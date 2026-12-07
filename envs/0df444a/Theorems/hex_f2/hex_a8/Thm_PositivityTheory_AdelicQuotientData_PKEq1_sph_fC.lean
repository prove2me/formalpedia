-- Prove2me | Theorems.hex_f2.hex_a8.Thm_PositivityTheory_AdelicQuotientData_PKEq1_sph_fC
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.sph_fC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:13.280611+00:00
-- url     : https://prove2.me/theorems/f2a8920d-1253-59be-b789-10262c8bd568
-- title:
--   PKEq1: sph f C
-- statement:
--   The PKEq1 construction uses the sph f C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L447-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L447-L522

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
open scoped ValuativeRel

theorem PositivityTheory.AdelicQuotientData.PKEq1.sph_fC (hG0 : jumpWindows.G0) (hP2 : P2) (hP3 : P3) (hK8 : K8) (hk : 1 ≤ k) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ)
    {S : Finset (Pl E)} (hS : ∀ w, w ∉ S → Cond ψ w)
    {α α' : Off E S → Fin k → ℂˣ} {U : Set (GA E k)} {φ φ' : XB E k} {η : (Fin k → Ad E) → ℝ}
    {s : (Fin k → Ad E) → GA E k} (hcut : Cut ψ S U φ η s) (hgood : Good ψ (k - 1) φ)
    (hsat : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α w)) φ) (hgood' : Good ψ (k - 1) φ')
    (hsat' : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α' w)) φ') :
    SphOff S (PW ψ (fC η s φ) φ') := by sorry
