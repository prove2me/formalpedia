-- Prove2me | Theorems.hex_f0.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_chart_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.ArchBd.chart_ratio
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:53:29.826768+00:00
-- url     : https://prove2.me/theorems/f079b830-2c02-5cbb-a56e-ab715c2d95c4
-- title:
--   Arch Bd: chart ratio
-- statement:
--   The Arch Bd construction uses the chart ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L135-L146

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.ArchBd.chart_ratio {F : Type} [Field F] (x : (Σ k, ι k) → F) (c : ∀ k, ι k) (hx : ∀ k, x ⟨k, c k⟩ ≠ 0)
    (a : K → ℤ) (dg dh : K → ℕ) (g h : MRing ι) (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh)
    (hd : ∀ k, (dg k : ℤ) = dh k + a k) (s : F) (e : aeval x g = s * aeval x h) :
    aeval (chartVec x c) g = s * (∏ k, x ⟨k, c k⟩ ^ (-a k)) * aeval (chartVec x c) h := by sorry
