-- Prove2me | Theorems.hex_fa.hex_49.Thm_SymQStab_Half_Certificate_C4_B9_P03_g04
-- name    : SymQStab.Half.Certificate.C4_B9_P03_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:59.979215+00:00
-- url     : https://prove2.me/theorems/fa4931fd-8edd-531d-9e2f-bce5b58615e8
-- title:
--   Exact Check 4 witness trees for B9 P03, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B9_P03.lean#L831-L874

import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B9_P03_g04 :
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40662336 45343811) (.lf 45958313 51268125)) (.spT (.lf 40642491 45234555) (.lf 45935883 51155977))) (.spC (.spT (.lf 40602801 45105694) (.lf 45891024 51021334)) (.spT (.lf 40513170 44993655) (.lf 45891024 50909295)))) (.spC (.spC (.spT (.lf 40563227 44865280) (.lf 45846296 50775154)) (.spT (.lf 40434158 44736736) (.lf 45801524 50640839))) (.spC (.spT (.lf 40434158 44624938) (.lf 45801524 50529041)) (.spT (.lf 40394710 44518987) (.lf 45756840 50417329))))) (.spC (.spC (.spC (.spT (.lf 40464331 44499455) (.lf 45734519 50305596)) (.spT (.lf 40444582 44390687) (.lf 45712199 50193994))) (.spC (.spT (.lf 40405086 44262388) (.lf 45667558 50060028)) (.spT (.lf 40315891 44173194) (.lf 45667558 49970833)))) (.spC (.spC (.spT (.lf 40296225 44064529) (.lf 45645281 49859340)) (.spT (.lf 40296225 43953090) (.lf 45645281 49747901))) (.spC (.spT (.lf 40276559 43844567) (.lf 45623004 49636550)) (.spT (.lf 40256892 43758287) (.lf 45600728 49547442)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40326553 43740224) (.lf 45578798 49437574)) (.spT (.lf 40326553 43651203) (.lf 45578798 49348553))) (.spC (.spT (.lf 40306843 43542646) (.lf 45556521 49237211)) (.spT (.lf 40306843 43453712) (.lf 45556521 49148277)))) (.spC (.spC (.spT (.lf 40287210 43345448) (.lf 45534330 49037240)) (.spT (.lf 40287210 43256514) (.lf 45534330 48948306))) (.spC (.spT (.lf 40267539 43170337) (.lf 45512097 48859350)) (.spT (.lf 40267539 43081447) (.lf 45512097 48770459))))) (.spC (.spC (.spC (.spT (.lf 40223113 43037389) (.lf 45512119 48681958)) (.spT (.lf 40267558 42992944) (.lf 45512119 48593067))) (.spC (.spT (.lf 40267548 42904032) (.lf 45512108 48504155)) (.spT (.lf 40247896 42817918) (.lf 45489896 48415307)))) (.spC (.spC (.spT (.lf 40247906 42729112) (.lf 45489907 48326503)) (.spT (.lf 40247906 42640265) (.lf 45489907 48237656))) (.spC (.spT (.lf 40247906 42573629) (.lf 45489907 48171020)) (.spT (.lf 40247906 42484782) (.lf 45489907 48082173))))))) = true) := by sorry
