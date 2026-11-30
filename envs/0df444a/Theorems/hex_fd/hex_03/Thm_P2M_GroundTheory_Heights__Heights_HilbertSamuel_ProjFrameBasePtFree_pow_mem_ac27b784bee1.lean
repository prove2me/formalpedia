-- Prove2me | Theorems.hex_fd.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_pow_mem_ac27b784bee1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_pow_mem_ac27b784bee1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:52.264372+00:00
-- url     : https://prove2.me/theorems/fd03fe4b-c10e-5c46-ba0c-cc4aeacdb05b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free pow mem ac27b784bee1: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free pow mem ac27b784bee1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free pow mem ac27b784bee1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free pow mem ac27b784bee1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L42-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L42-L87

import Mathlib
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_86.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameBasePtFree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameBasePtFree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_pow_mem_ac27b784bee1 (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) (x : Ix κ → Ω)
    (e : Fin (D + 1) → Ix κ) (hfr : IsProjFrame x e) (p : Ix κ) :
    ∃ N : ℕ, (X p : MvPolynomial (Ix κ) ℤ) ^ N ∈
      coordIdeal ℤ x ⊔ Ideal.span (Set.range fun k => (X (e k) : MvPolynomial (Ix κ) ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameBasePtFree».«pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_pow_mem_ac27b784bee1
