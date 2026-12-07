-- Prove2me | Theorems.hex_e1.hex_3d.Thm_PositivityTheory_AdelicQuotientData_PKEq1_pos_fC
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.pos_fC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:35.52186+00:00
-- url     : https://prove2.me/theorems/e13d0226-93a5-55a7-972d-1997858a836f
-- title:
--   PKEq1: pos f C
-- statement:
--   The PKEq1 construction uses the pos f C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L177-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L177-L229

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKEq1.pos_fC (hG0 : jumpWindows.G0) (hD0 : D0) (hP2 : P2) (hP3 : P3) (hC0 : C0) (hk : 1 ≤ k) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ)
    {S : Finset (Pl E)} {u : ℝ} {U U₀ : Set (GA E k)} {φ φ' : XB E k} {η : (Fin k → Ad E) → ℝ}
    {s : (Fin k → Ad E) → GA E k} (hcut : Cut ψ S U φ η s) (hgood : Good ψ (k - 1) φ) (hgood' : Good ψ (k - 1) φ')
    (hUU : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U₀)
    (hKU : ∀ c ∈ U₀, 1 / 2 ≤ Dt c ∧ Dt c ≤ 2 ∧ 0 < (conj (Wh ψ φ' c) * (Dt c : ℂ) ^ ((u : ℂ) * Complex.I)).re)
    (hbump : ∃ C, C ⊆ U ∧ (∀ c ∈ C, GlobalTheory (k - 1) c) ∧ Bump ψ S (fun g => InS S g ∧ Mir (k - 1) g) C (Wh ψ φ))
    (hsph : SphOff S (PW ψ (fC η s φ) φ')) :
    ∃ a b : ℝ, 0 < a ∧ ∀ g ∈ G0 S, PW ψ (fC η s φ) φ' g ≠ 0 →
      a ≤ Dt g ∧ Dt g ≤ b ∧ 0 ≤ (PW ψ (fC η s φ) φ' g * (Dt g : ℂ) ^ ((u : ℂ) * Complex.I)).re := by sorry
