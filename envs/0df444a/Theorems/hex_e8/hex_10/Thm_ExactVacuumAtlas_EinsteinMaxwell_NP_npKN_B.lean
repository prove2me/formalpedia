-- Prove2me | Theorems.hex_e8.hex_10.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_npKN_B
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.npKN_B
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:25:41.381838+00:00
-- url     : https://prove2.me/theorems/e8108c92-c88c-4f4c-a09e-c920cff19f5f
-- title:
--   B-suffixed KN spin coefficients
-- statement:
--   B-suffixed KN spin coefficients
--
--   On domReg, the theorem gives the eight displayed KN background formulas for npRhoB, npTauB, npPiB, npMuB, npEpsB, npBetaB, npAlphaB and npGammaB. These are the B-suffixed, index-swapped spin coefficients; npKappaB is not one of the conclusions of this node. The theorem does not assert a numerical conjugation rule for complexified variations.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 背景的八个 B 后缀系数闭式：RhoB、TauB、PiB、MuB、EpsB、BetaB、AlphaB、GammaB；本条不包含 KappaB，也不对复化扰动附加数值共轭规则。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/V03Res.lean#L26-L48; SHA-256 428706d4df792e38c8711c2b24c8ab30316521cacd37941872e4003eb33e73a5. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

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
import Definitions.hex_ec.hex_d8.Def_Atlas_EinsteinMaxwell_NP_V03C3
import Definitions.hex_f9.hex_b7.Def_Atlas_EinsteinMaxwell_NP_V03Cplx
import Definitions.hex_dd.hex_b3.Def_Atlas_EinsteinMaxwell_NP_V03Family
import Definitions.hex_e9.hex_6b.Def_Atlas_EinsteinMaxwell_NP_V03LinKN
import Definitions.hex_f5.hex_92.Def_Atlas_EinsteinMaxwell_NP_V03LinMx
import Definitions.hex_a4.hex_31.Def_Atlas_EinsteinMaxwell_NP_V03Mode
import Definitions.hex_4f.hex_74.Def_Atlas_EinsteinMaxwell_NP_V03Realize
import Definitions.hex_07.hex_0a.Def_Atlas_EinsteinMaxwell_NP_V03Res
import Definitions.hex_28.hex_b1.Def_Atlas_EinsteinMaxwell_NP_V03Src
import Definitions.hex_25.hex_90.Def_Atlas_EinsteinMaxwell_NP_V03Tan
import Definitions.hex_07.hex_b4.Def_Atlas_EinsteinMaxwell_NP_V03Var
import Definitions.hex_5e.hex_e9.Def_Atlas_EinsteinMaxwell_Variation_Defs
import Definitions.hex_27.hex_91.Def_Atlas_EinsteinMaxwell_Variation_Local
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
import Definitions.hex_82.hex_ae.Def_Hintz2026_Chiral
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
variable {M a Q : ℝ} {x : Pt 4}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.npKN_B (hx : x ∈ domReg M a Q) :
    npRhoB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x = -1 / qK a x ∧
    npTauB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = I * ((a * Real.sin (x 2) : ℝ) : ℂ) / (((Real.sqrt 2 : ℝ) : ℂ) * ((Sig a (x 1) (x 2) : ℝ) : ℂ)) ∧
    npPiB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = -(I * ((a * Real.sin (x 2) : ℝ) : ℂ)) / (((Real.sqrt 2 : ℝ) : ℂ) * qK a x ^ 2) ∧
    npMuB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = -((Del M a Q (x 1) : ℝ) : ℂ) / (2 * ((Sig a (x 1) (x 2) : ℝ) : ℂ) * qK a x) ∧
    npEpsB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x = 0 ∧
    npBetaB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) / (2 * ((Real.sqrt 2 : ℝ) : ℂ) * qbarK a x) ∧
    npAlphaB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = -(I * ((a * Real.sin (x 2) : ℝ) : ℂ)) / (((Real.sqrt 2 : ℝ) : ℂ) * qK a x ^ 2)
        - ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) / (2 * ((Real.sqrt 2 : ℝ) : ℂ) * qK a x) ∧
    npGammaB (gKN M a Q) (giKN M a Q) (knE M a Q) (knTh M a Q) x
      = -((Del M a Q (x 1) : ℝ) : ℂ) / (2 * ((Sig a (x 1) (x 2) : ℝ) : ℂ) * qK a x)
        + (((x 1 - M) / (2 * Sig a (x 1) (x 2)) : ℝ) : ℂ) := by sorry
