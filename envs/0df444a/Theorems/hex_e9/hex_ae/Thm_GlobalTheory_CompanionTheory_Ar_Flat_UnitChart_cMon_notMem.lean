-- Prove2me | Theorems.hex_e9.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_cMon_notMem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.cMon_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:49.444208+00:00
-- url     : https://prove2.me/theorems/e9aedb10-ce11-4c15-8df9-a7ad4ee7eac1
-- title:
--   Unit Chart: c Mon not Mem
-- statement:
--   The Unit Chart construction uses the c Mon not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L101-L106

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.cMon_notMem {W : Ideal (MRing ι)} [hW : W.IsPrime] {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) (m : K → ℕ) : cMon c m ∉ W := by sorry
