-- Prove2me | Theorems.hex_f7.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:22.763028+00:00
-- url     : https://prove2.me/theorems/f70c35f8-6395-5244-bd51-9e3bdab1ee47
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp relation cd0d0c5b4062: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp relation cd0d0c5b4062
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp relation cd0d0c5b4062 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen comp relation cd0d0c5b4062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L94-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L94-L112

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062 (h𝓜 : KH.IsMGraded S ι 𝓜) {E F G : K → ℤ} {n : ℕ} {q : MRingOver S ι} {m₀ : M}
    (hm₀ : m₀ ∈ 𝓜 E) {b : Fin n → MRingOver S ι} {m₁ : Fin n → M} (hm₁ : ∀ i, m₁ i ∈ 𝓜 F)
    (h : q • m₀ = ∑ i, b i • m₁ i) :
    comp (G - E) q • m₀ = ∑ i, comp (G - F) (b i) • m₁ i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«comp_relation» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062
