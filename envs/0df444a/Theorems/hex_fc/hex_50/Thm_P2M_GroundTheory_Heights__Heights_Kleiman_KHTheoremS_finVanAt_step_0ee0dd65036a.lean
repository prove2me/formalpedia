-- Prove2me | Theorems.hex_fc.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:12.142878+00:00
-- url     : https://prove2.me/theorems/fc50e32e-0a5e-5836-8dd4-d452ded9415b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At step 0ee0dd65036a: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At step 0ee0dd65036a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At step 0ee0dd65036a construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At step 0ee0dd65036a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L39-L64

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S) (n : ℕ) (ih : FinVanAt S K ι (n + 1)) :
    FinVanAt S K ι n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«finVanAt_step» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a
