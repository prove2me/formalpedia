-- Prove2me | Theorems.hex_e1.hex_e9.Thm_GlobalTheory_PullSharp_cube_pull_sharp
-- name    : GlobalTheory.PullSharp.cube_pull_sharp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:46.515534+00:00
-- url     : https://prove2.me/theorems/e1e91768-e4ee-5d22-a006-e20740569ab2
-- title:
--   Pull Sharp: cube pull sharp
-- statement:
--   The Pull Sharp construction uses the cube pull sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/GtBaseChangeSharp.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/GtBaseChangeSharp.lean#L13-L18

import Mathlib
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_GtBaseChangeSharp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullSharp

theorem GlobalTheory.PullSharp.cube_pull_sharp {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G]
    [GrpObj G'] [IsCommMonObj G'] (m : CubeMap G' G) (L : RigLB G) (c : CubicalStr G L) :
    ∃ (hL : (L.L.pull m.F).IsLB) (hr : (m.rigPull L.L L.rig).IsGen)
      (c' : CubicalStr G' (m.rigLB L hL hr)), c'.t = m.thetaPull L.L c.t := by sorry
