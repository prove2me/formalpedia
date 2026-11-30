-- Prove2me | Theorems.hex_e9.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:32.91078+00:00
-- url     : https://prove2.me/theorems/e927ebe8-babd-59a4-90ff-9a54f38fe10c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S add nonneg of le d79ce41382ec: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S add nonneg of le d79ce41382ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S add nonneg of le d79ce41382ec construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S add nonneg of le d79ce41382ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L28-L32

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec (e c : K → ℤ) (h : ∀ k, ∑ l, |e l| ≤ c k) (k : K) : 0 ≤ c k + e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«add_nonneg_of_le» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec
