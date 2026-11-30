-- Prove2me | Theorems.hex_e9.hex_d9.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_knRealize
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.knRealize
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:23:13.144772+00:00
-- url     : https://prove2.me/theorems/e9d9143b-c2a9-43a2-9eff-6f073e94fc20
-- title:
--   Realisation: every compatible real frame tangent at Kerr–Newman is the tangent of a kinematic family
-- statement:
--   Realisation: every compatible real frame tangent at Kerr–Newman is the tangent of a kinematic family
--
--   For every real M, a, Q, every open U ⊆ domReg M a Q and every RealFrameTangent (gKN) (knE) U h f B (C^∞ f and B, antisymmetric f, real pattern of B, first-order Gram relation) there are families g, gi, F, E, Θ on an open W ⊆ ℝ × ℝ⁴ with KNFam M a Q g gi F E Θ W (Kerr–Newman background at ε = 0), NPTangent g F E W h f B (the tangent is exactly (h, f, B)) and {y : (0, y) ∈ W} = U. The family is kinematic only: it is NOT required to solve the Einstein–Maxwell equations for ε ≠ 0.
--
--   **Scope.** Every real M, a, Q; open U ⊆ domReg.
--
--   **中文摘要** 对 KN 背景上任意相容实标架切向，存在以其为切向的运动学族（ε=0 为 KN，切片恰为 U）；族本身不要求满足场方程。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/V03Tan.lean#L149-L160; SHA-256 88d223b286fff847db42a44c2b8c71064c081113221bdb31e78120407fc8aaad. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_d0.hex_0e.Def_Atlas_EinsteinMaxwell_NP_Basic
import Definitions.hex_00.hex_cd.Def_Atlas_EinsteinMaxwell_NP_Bianchi
import Definitions.hex_91.hex_2b.Def_Atlas_EinsteinMaxwell_NP_CCalc
import Definitions.hex_7d.hex_22.Def_Atlas_EinsteinMaxwell_NP_FrameConn
import Definitions.hex_60.hex_de.Def_Atlas_EinsteinMaxwell_NP_FrameNull
import Definitions.hex_f6.hex_8c.Def_Atlas_EinsteinMaxwell_NP_KNComm
import Definitions.hex_ea.hex_e0.Def_Atlas_EinsteinMaxwell_NP_KNFaraday
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_6b.hex_09.Def_Atlas_EinsteinMaxwell_NP_KNSpin
import Definitions.hex_a6.hex_e6.Def_Atlas_EinsteinMaxwell_NP_KNWeyl
import Definitions.hex_49.hex_16.Def_Atlas_EinsteinMaxwell_NP_ModeOperators
import Definitions.hex_b8.hex_d6.Def_Atlas_EinsteinMaxwell_NP_NPBianchi
import Definitions.hex_82.hex_d3.Def_Atlas_EinsteinMaxwell_NP_NPMaxwell
import Definitions.hex_92.hex_c2.Def_Atlas_EinsteinMaxwell_NP_NPRicci
import Definitions.hex_e2.hex_5f.Def_Atlas_EinsteinMaxwell_NP_NPScalars
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_f9.hex_b7.Def_Atlas_EinsteinMaxwell_NP_V03Cplx
import Definitions.hex_dd.hex_b3.Def_Atlas_EinsteinMaxwell_NP_V03Family
import Definitions.hex_e9.hex_6b.Def_Atlas_EinsteinMaxwell_NP_V03LinKN
import Definitions.hex_f5.hex_92.Def_Atlas_EinsteinMaxwell_NP_V03LinMx
import Definitions.hex_4f.hex_74.Def_Atlas_EinsteinMaxwell_NP_V03Realize
import Definitions.hex_28.hex_b1.Def_Atlas_EinsteinMaxwell_NP_V03Src
import Definitions.hex_25.hex_90.Def_Atlas_EinsteinMaxwell_NP_V03Tan
import Definitions.hex_07.hex_b4.Def_Atlas_EinsteinMaxwell_NP_V03Var
import Definitions.hex_5e.hex_e9.Def_Atlas_EinsteinMaxwell_Variation_Defs
import Definitions.hex_27.hex_91.Def_Atlas_EinsteinMaxwell_Variation_Local
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
import Definitions.hex_7b.hex_bb.Def_Hintz2026_Core
import Definitions.hex_df.hex_e4.Def_Hintz2026_Domain
import Definitions.hex_85.hex_fb.Def_Hintz2026_System1
import Definitions.hex_9c.hex_35.Def_Hintz2026_System4
open Complex Filter Topology
open scoped ComplexConjugate Matrix ContDiff
open ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.Variation
open ExactVacuumAtlas.EinsteinMaxwell.KN (Sig Del gKN giKN domReg domKN faradayKN)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable {M a Q : ℝ}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.knRealize {U : Set (Pt 4)} (hU : IsOpen U) (hUD : U ⊆ domReg M a Q) {h : Metric 4} {f : TwoForm 4}
    {B : Fin 4 → Fin 4 → Pt 4 → ℂ} (ht : RealFrameTangent (gKN M a Q) (knE M a Q) U h f B) :
    ∃ (g gi : ℝ → Metric 4) (F : ℝ → TwoForm 4) (E Θ : ℝ → Fin 4 → Fin 4 → Pt 4 → ℂ) (W : Set (ℝ × Pt 4)),
      KNFam M a Q g gi F E Θ W ∧ NPTangent g F E W h f B ∧ {y | ((0 : ℝ), y) ∈ W} = U := by sorry
