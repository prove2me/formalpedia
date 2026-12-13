-- Prove2me | Theorems.hex_e8.hex_d7.Thm_SymQStab_Half_Certificate_C4_B12_P01_g04
-- name    : SymQStab.Half.Certificate.C4_B12_P01_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:56.484124+00:00
-- url     : https://prove2.me/theorems/e8d7a75b-9c95-5578-aea7-8948ce949473
-- title:
--   Exact Check 4 witness trees for B12 P01, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B12_P01.lean#L816-L899

import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

theorem SymQStab.Half.Certificate.C4_B12_P01_g04 :
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12829437 19524958) (.lf 14861249 22659752)) (.spT (.lf 12810608 19478664) (.lf 14839437 22608858))) (.lf 18964800 28913035)) (.spT (.spC (.spT (.lf 12790567 19437756) (.lf 14816222 22563052)) (.spT (.lf 12720281 19397479) (.lf 14801781 22519730))) (.lf 18927796 28820523))) (.spC (.spT (.spC (.spT (.lf 12701654 19348516) (.lf 14780106 22466195)) (.spT (.lf 12695461 19306798) (.lf 14772900 22422957))) (.lf 18890863 28709726)) (.spT (.spC (.spT (.lf 12676882 19269856) (.lf 14751281 22381454)) (.spT (.lf 12658330 19224039) (.lf 14729694 22331084))) (.lf 18863218 28617576)))) (.spC (.spC (.spT (.spC (.spT (.lf 12646062 19180434) (.lf 14715418 22284467)) (.spT (.lf 12633712 19140353) (.lf 14701047 22241355))) (.lf 18835734 28525873)) (.spT (.spC (.spT (.lf 12609061 19100624) (.lf 14672362 22195575)) (.spT (.lf 12596736 19060622) (.lf 14658020 22152548))) (.lf 18798982 28424804))) (.spC (.spT (.spC (.spT (.lf 12584422 19030086) (.lf 14643691 22118989)) (.spT (.lf 12572109 18975794) (.lf 14629363 22061675))) (.lf 18780605 28342128)) (.spT (.spC (.spT (.lf 12559867 18928042) (.lf 14615118 22010918)) (.spT (.lf 12535288 18891173) (.lf 14586517 21968017))) (.lf 18743960 28250515))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12528897 18852510) (.lf 14579080 21927784)) (.spT (.lf 12516625 18812684) (.lf 14564800 21884947))) (.lf 18716054 28158092)) (.spT (.spC (.spT (.lf 12494623 18778131) (.lf 14539198 21844994)) (.spT (.lf 12482493 18738762) (.lf 14525082 21802646))) (.lf 18688651 28066750))) (.spC (.spT (.spC (.spT (.lf 12470244 18705091) (.lf 14510829 21765969)) (.spT (.lf 12458137 18665798) (.lf 14496741 21723705))) (.lf 18652186 27975585)) (.spT (.spC (.spT (.lf 12445982 18621142) (.lf 14482598 21676065)) (.spT (.lf 12427840 18583372) (.lf 14461486 21633842))) (.lf 18633988 27893698)))) (.spC (.spC (.spT (.spC (.spT (.lf 12302745 18443012) (.lf 14447260 21603350)) (.spT (.lf 12290777 18403925) (.lf 14433206 21561188))) (.lf 18606604 27811844)) (.spT (.spC (.spT (.lf 12272782 18368990) (.lf 14412074 21521632)) (.spT (.lf 12266807 18328426) (.lf 14405058 21479532))) (.lf 18579361 27721036))) (.spC (.spT (.spC (.spT (.lf 12248917 18292806) (.lf 14384049 21439317)) (.spT (.lf 12236978 18253814) (.lf 14370029 21397258))) (.lf 18561306 27639707)) (.spT (.spC (.spT (.lf 12225031 18221582) (.lf 14355999 21361957)) (.spT (.lf 12213110 18182648) (.lf 14342000 21319960))) (.lf 18534143 27567272)))))) = true) := by sorry
