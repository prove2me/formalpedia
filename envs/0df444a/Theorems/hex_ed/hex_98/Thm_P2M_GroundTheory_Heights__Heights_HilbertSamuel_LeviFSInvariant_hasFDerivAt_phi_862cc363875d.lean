-- Prove2me | Theorems.hex_ed.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_phi_862cc363875d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_phi_862cc363875d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:06.668976+00:00
-- url     : https://prove2.me/theorems/ed988bcc-3eec-5567-be63-d35b974a4f08
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At phi 862cc363875d: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At phi 862cc363875d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At phi 862cc363875d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At phi 862cc363875d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L54-L60

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_phi_862cc363875d {z : J → ℂ} (hz : sqSum z ≠ 0) :
    HasFDerivAt phi ((sqSum z)⁻¹ • reInner z) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«hasFDerivAt_phi» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_phi_862cc363875d
