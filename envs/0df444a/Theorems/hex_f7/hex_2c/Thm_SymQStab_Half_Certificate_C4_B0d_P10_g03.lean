-- Prove2me | Theorems.hex_f7.hex_2c.Thm_SymQStab_Half_Certificate_C4_B0d_P10_g03
-- name    : SymQStab.Half.Certificate.C4_B0d_P10_g03
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:17:03.052586+00:00
-- url     : https://prove2.me/theorems/f72ca9dc-c08e-5c3b-9464-6ead45b134fa
-- title:
--   Exact Check 4 witness trees for B0d P10, group 4
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d_P10.lean#L841-L969

import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

theorem SymQStab.Half.Certificate.C4_B0d_P10_g03 :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14907528 14907528) (.lf 16150378 16232442)) (.spT (.lf 14904646 14904646) (.lf 16150378 16232442))) (.lf 21423882 21423882)) (.spT (.spC (.spT (.lf 14901788 14901788) (.lf 16142496 16224560)) (.spT (.lf 14898954 14898954) (.lf 16142496 16224560))) (.lf 21415665 21415665))) (.spC (.spT (.lf 26638120 26638120) (.lf 29131157 29292477)) (.spT (.lf 26627904 26627904) (.lf 29116940 29278260)))) (.spT (.spC (.spT (.spC (.spT (.lf 14896143 14896143) (.lf 16142492 16224579)) (.spT (.lf 14893357 14893357) (.lf 16134614 16216701))) (.lf 21407587 21407587)) (.spT (.spC (.spT (.lf 14890594 14890594) (.lf 16137137 16216715)) (.spT (.lf 14887855 14887855) (.lf 16129253 16208831))) (.lf 21399645 21399645))) (.spC (.spT (.lf 26617859 26617859) (.lf 29102723 29264027)) (.spT (.lf 26607984 26607984) (.lf 29102723 29249816))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14885140 14885140) (.lf 16126743 16207590)) (.spT (.lf 14882449 14882449) (.lf 16126743 16207590))) (.lf 21391841 21391841)) (.spT (.spC (.spT (.lf 14879781 14879781) (.lf 16118869 16199719)) (.spT (.lf 14877137 14877137) (.lf 16118869 16199719))) (.lf 21384173 21384173))) (.spC (.spT (.lf 26598280 26598280) (.lf 29088526 29238142)) (.spT (.lf 26588746 26588746) (.lf 29074323 29223938)))) (.spT (.spC (.spT (.spC (.spT (.lf 14874517 14874517) (.lf 16118869 16191884)) (.spT (.lf 14871920 14871920) (.lf 16118869 16191884))) (.lf 21376641 21376641)) (.spT (.spC (.spT (.lf 14869347 14869347) (.lf 16111002 16189351)) (.spT (.lf 14866798 14866798) (.lf 16111002 16189351))) (.lf 21369245 21369245))) (.spC (.spT (.lf 26579381 26579381) (.lf 29074323 29223907)) (.spT (.lf 26570185 26570185) (.lf 29060133 29209717)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14864272 14864272) (.lf 16111006 16181528)) (.spT (.lf 14861770 14861770) (.lf 16103143 16181528))) (.lf 21361985 21361985)) (.spT (.spC (.spT (.lf 14859291 14859291) (.lf 16103139 16173670)) (.spT (.lf 14856836 14856836) (.lf 16103139 16173670))) (.lf 21354860 21354860))) (.spC (.spT (.lf 26561158 26561158) (.lf 29060140 29195543)) (.spT (.lf 26552299 26552299) (.lf 29045958 29181360)))) (.spT (.spC (.spT (.spC (.spT (.lf 14854404 14854404) (.lf 16095280 16171153)) (.spT (.lf 14851996 14851996) (.lf 16095280 16171153))) (.lf 21347869 21347869)) (.spT (.spC (.spT (.lf 14849611 14849611) (.lf 16095277 16163299)) (.spT (.lf 14847250 14847250) (.lf 16095277 16163299))) (.lf 21341014 21341014))) (.spC (.spT (.lf 26543607 26543607) (.lf 29031775 29169689)) (.spT (.lf 26535083 26535083) (.lf 29031775 29169689))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14844911 14844911) (.lf 16087429 16156725)) (.spT (.lf 14842597 14842597) (.lf 16087429 16156725))) (.lf 21334293 21334293)) (.spT (.spC (.spT (.lf 14840305 14840305) (.lf 16087425 16156725)) (.spT (.lf 14838037 14838037) (.lf 16079574 16148874))) (.lf 21327706 21327706))) (.spC (.spT (.lf 26526726 26526726) (.lf 29017613 29151440)) (.spT (.lf 26518536 26518536) (.lf 29017613 29137271)))) (.spT (.spC (.spT (.spC (.spT (.lf 14835792 14835792) (.lf 16079578 16147346)) (.spT (.lf 14833570 14833570) (.lf 16079578 16147346))) (.lf 21321252 21321252)) (.spT (.spC (.spT (.lf 14831371 14831371) (.lf 16079574 16139498)) (.spT (.lf 14829196 14829196) (.lf 16071726 16139498))) (.lf 21314932 21314932))) (.spC (.spT (.lf 26510512 26510512) (.lf 29003451 29129695)) (.spT (.lf 26502654 26502654) (.lf 29003451 29129695)))))) = true) := by sorry
