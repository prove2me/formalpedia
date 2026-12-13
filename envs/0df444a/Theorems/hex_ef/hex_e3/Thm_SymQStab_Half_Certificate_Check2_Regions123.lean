-- Prove2me | Theorems.hex_ef.hex_e3.Thm_SymQStab_Half_Certificate_Check2_Regions123
-- name    : SymQStab.Half.Certificate.Check2_Regions123
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:30.222482+00:00
-- url     : https://prove2.me/theorems/efe35224-add1-5a62-a665-b83f99c2eebb
-- title:
--   The two-point inequality in regions 1 through 3
-- statement:
--   The two-point inequality in regions 1 through 3. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Check2/Regions123.lean

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

theorem SymQStab.Half.Certificate.Check2_Regions123 :
    (∀ (al mu lam p d : ℝ), TwoPtIneq al mu lam p p d) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    (h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    (hdLo : 5 / 1000 ≤ b.dLoR)
    (h3 : C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    (h3a : C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (h3b : C2Cover (fun p0a p0b va vb _ _ tag =>
        checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
      B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    (h3c : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
      pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 1 / 2 ≤ p0 ∧ p0 ≤ 63 / 64 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1), TwoPtIneq b.alR b.muR b.lamR p0 p1 d) := by sorry
