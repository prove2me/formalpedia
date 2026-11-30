-- Prove2me | Theorems.hex_ed.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_sec_int_188c567fa42d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_sec_int_188c567fa42d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:45.681314+00:00
-- url     : https://prove2.me/theorems/eda6b32e-ad7c-599e-89df-0847f9337476
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank sec int 188c567fa42d: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank sec int 188c567fa42d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank sec int 188c567fa42d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Rank finrank sec int 188c567fa42d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L93-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsRank.lean#L93-L108

import Mathlib
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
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
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsRank
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_sec_int_188c567fa42d [Fintype J] (x : J → Ω) (n : ℕ) :
    Module.finrank ℤ (sec ℤ x n) = Module.finrank ℚ (sec ℚ x n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsRank».«finrank_sec_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_finrank_sec_int_188c567fa42d
