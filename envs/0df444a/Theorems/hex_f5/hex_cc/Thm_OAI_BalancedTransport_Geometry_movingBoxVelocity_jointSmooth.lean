-- Prove2me | Theorems.hex_f5.hex_cc.Thm_OAI_BalancedTransport_Geometry_movingBoxVelocity_jointSmooth
-- name    : OAI.BalancedTransport.Geometry.movingBoxVelocity_jointSmooth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:10:44.987527+00:00
-- url     : https://prove2.me/theorems/f5cc910f-6cdb-4523-8f79-fb24a3b190c2
-- title:
--   Moving-box velocities are jointly smooth
-- statement:
--   Let $c,d:\mathbb R\to\mathbb R^3$ be $C^\infty$ curves with $d_i(t)\ne0$ for all $t$ and $i$. Let $a,b\in\mathbb R^3$ and $\eta\in\mathbb R$. The moving-box velocity $u$ of the box with corners $c(t)+d(t)a$ and $c(t)+d(t)b$ (products taken coordinatewise) is the curl of a box cutoff times an affine potential with translation velocity $c'(t)$ and rates $d_i'(t)/d_i(t)$. Then
--   $$
--   (t,x)\mapsto u(t,x)\ \text{ is }C^\infty\text{ on }\mathbb R\times\mathbb R^3 .
--   $$
--
--   So box motions produce velocity fields that are smooth in space and time together.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/TimeRegularity.lean#L89-L107

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology
open Filter Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem OAI.BalancedTransport.Geometry.movingBoxVelocity_jointSmooth {c d : ℝ → Space}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hn : ∀ t i, d t i ≠ 0) (a b : Space) (η : ℝ) :
    JointSmooth (movingBoxVelocity a b c d η) := by sorry
