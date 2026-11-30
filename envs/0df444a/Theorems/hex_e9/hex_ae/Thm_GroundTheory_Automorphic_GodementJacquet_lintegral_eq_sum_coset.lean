-- Prove2me | Theorems.hex_e9.hex_ae.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_sum_coset
-- name    : GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_coset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:27.892137+00:00
-- url     : https://prove2.me/theorems/e9ae0d83-5294-57b1-a9ac-73bfa88d0b23
-- title:
--   Godement Jacquet: lintegral eq sum coset
-- statement:
--   The Godement Jacquet construction uses the lintegral eq sum coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L185-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L185-L213

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]

theorem GroundTheory.Automorphic.GodementJacquet.lintegral_eq_sum_coset (μ : Measure H) [μ.IsMulLeftInvariant] (L : Subgroup H)
    (hL : IsOpen (L : Set H)) [Fintype (H ⧸ L)] {u : H → ℝ≥0∞}
    (hu : ∀ h, ∀ l ∈ L, u (h * l) = u h) :
    ∫⁻ h, u h ∂μ = μ L * ∑ q : H ⧸ L, u q.out := by sorry
