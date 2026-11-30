-- Prove2me | Theorems.hex_ee.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:28.346125+00:00
-- url     : https://prove2.me/theorems/ee3b6554-0a4c-5528-b97b-0ba61a2a67b1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map injective b309a64d4e2e: P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map injective b309a64d4e2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map injective b309a64d4e2e construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES cech Map injective b309a64d4e2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L62-L66

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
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
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e {f : M →ₗ[MRingOver S ι] N} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (KH.cechMap S ι f n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«cechMap_injective» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
