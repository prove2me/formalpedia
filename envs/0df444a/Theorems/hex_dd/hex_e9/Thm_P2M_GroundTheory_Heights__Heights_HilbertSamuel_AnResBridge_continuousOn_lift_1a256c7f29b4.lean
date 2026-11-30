-- Prove2me | Theorems.hex_dd.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_continuousOn_lift_1a256c7f29b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_continuousOn_lift_1a256c7f29b4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:00.956462+00:00
-- url     : https://prove2.me/theorems/dde99abc-e2ee-5ebe-8af0-5b1431820083
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge continuous On lift 1a256c7f29b4: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge continuous On lift 1a256c7f29b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge continuous On lift 1a256c7f29b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge continuous On lift 1a256c7f29b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L41-L50

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_continuousOn_lift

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial ReciprocityTheory.AnForm.M Filter Topology MeasureTheory
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_continuousOn_lift_1a256c7f29b4 (R : AnRes P J e) (x : R.X) (p : Σ k, ι k) :
    ContinuousOn (fun z => R.lift x z p) (R.U x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«continuousOn_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_continuousOn_lift_1a256c7f29b4
