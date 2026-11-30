-- Prove2me | Theorems.hex_de.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_local_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.SecLow.local_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:40:55.573126+00:00
-- url     : https://prove2.me/theorems/debf7f8c-cb38-5a9b-bb4d-282efcf926e1
-- title:
--   Sec Low: local bound
-- statement:
--   The Sec Low construction uses the local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L165-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L165-L210

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Ht.SecLow.local_bound (v : FinitePlace L) (y : (Σ k, ι k) → Ω) (a : K → ℤ) (u : Ω) (q m : ℕ) (hm : 0 < m)
    (hu : (m : Ω) * u ^ q ∈ chartLatNm y a q) (w : (Σ k, ι k) → L) (hw : w ∈ ptsOver L (mCoordIdeal y))
    {val : L} (hval : val ≠ 0) (hv : HasVal y a u w val) :
    Real.log (v (m : L)) + q * Real.log (v val) ≤
      q * ∑ k, (a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) := by sorry
