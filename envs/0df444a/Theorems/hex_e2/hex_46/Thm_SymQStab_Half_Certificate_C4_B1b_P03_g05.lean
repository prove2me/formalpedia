-- Prove2me | Theorems.hex_e2.hex_46.Thm_SymQStab_Half_Certificate_C4_B1b_P03_g05
-- name    : SymQStab.Half.Certificate.C4_B1b_P03_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:40.561875+00:00
-- url     : https://prove2.me/theorems/e2465b3c-89c3-5f94-82e2-b3d8d89a2165
-- title:
--   Exact Check 4 witness trees for B1b P03, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P03.lean#L821-L949

import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

theorem SymQStab.Half.Certificate.C4_B1b_P03_g05 :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14445608 14445608) (.lf 15184637 16427541)) (.spT (.lf 14409457 14409457) (.lf 15140280 16375792))) (.lf 21303857 21303857)) (.spT (.spC (.spT (.lf 14373546 14373546) (.lf 15081340 16310328)) (.spT (.lf 14337873 14337873) (.lf 15051884 16280872))) (.lf 21220616 21220616))) (.spC (.spT (.lf 26804941 26804941) (.lf 28304502 30641359)) (.spT (.lf 26712565 26712565) (.lf 28235332 30572189)))) (.spT (.spC (.spT (.spC (.spT (.lf 14302436 14302436) (.lf 15029825 16259628)) (.spT (.lf 14267232 14267232) (.lf 15000527 16230330))) (.lf 21138532 21138532)) (.spT (.spC (.spT (.lf 14232259 14232259) (.lf 14963954 16191607)) (.spT (.lf 14197515 14197515) (.lf 14934756 16162409))) (.lf 21057583 21057583))) (.spC (.spT (.lf 26621514 26621514) (.lf 28139139 30475131)) (.spT (.lf 26531762 26531762) (.lf 28056781 30392773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14162997 14162997) (.lf 14884004 16106415)) (.spT (.lf 14128703 14128703) (.lf 14854919 16077331))) (.lf 20977745 20977745)) (.spT (.spC (.spT (.lf 14094631 14094631) (.lf 14825990 16048311)) (.spT (.lf 14060780 14060780) (.lf 14782597 16004918))) (.lf 20898999 20898999))) (.spC (.spT (.lf 26443284 26443284) (.lf 27906997 30228303)) (.spT (.lf 26356055 26356055) (.lf 27825318 30146624)))) (.spT (.spC (.spT (.spC (.spT (.lf 14027146 14027146) (.lf 14757936 15979381)) (.spT (.lf 13993727 13993727) (.lf 14729224 15950669))) (.lf 20821321 20821321)) (.spT (.spC (.spT (.lf 13960523 13960523) (.lf 14686044 15908338)) (.spT (.lf 13927530 13927530) (.lf 14635994 15851138))) (.lf 20744692 20744692))) (.spC (.spT (.lf 26270050 26270050) (.lf 27730456 30048963)) (.spT (.lf 26185247 26185247) (.lf 27649294 29967801)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13894746 13894746) (.lf 14614370 15830400)) (.spT (.lf 13862170 13862170) (.lf 14585909 15801940))) (.lf 20669092 20669092)) (.spT (.spC (.spT (.lf 13829800 13829800) (.lf 14536080 15738666)) (.spT (.lf 13797633 13797633) (.lf 14500626 15710302))) (.lf 20594502 20594502))) (.spC (.spT (.lf 26101621 26101621) (.lf 27615066 29945885)) (.spT (.lf 26019151 26019151) (.lf 27534320 29865139)))) (.spT (.spC (.spT (.spC (.spT (.lf 13765668 13765668) (.lf 14469275 15675450)) (.spT (.lf 13733902 13733902) (.lf 14448080 15654255))) (.lf 20520901 20520901)) (.spT (.spC (.spT (.lf 13702335 13702335) (.lf 14413029 15619050)) (.spT (.lf 13670964 13670964) (.lf 14370845 15569835))) (.lf 20448272 20448272))) (.spC (.spT (.lf 25937814 25937814) (.lf 27440372 29768262)) (.spT (.lf 25857590 25857590) (.lf 27360137 29688027))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13639787 13639787) (.lf 14342665 15537103)) (.spT (.lf 13608803 13608803) (.lf 14314680 15509118))) (.lf 20376597 20376597)) (.spT (.spC (.spT (.lf 13578009 13578009) (.lf 14279759 15474859)) (.spT (.lf 13547405 13547405) (.lf 14244879 15439979))) (.lf 20305858 20305858))) (.spC (.spT (.lf 25778458 25778458) (.lf 27279769 29604966)) (.spT (.lf 25700397 25700397) (.lf 27200004 29525201)))) (.spT (.spC (.spT (.spC (.spT (.lf 13516987 13516987) (.lf 14227804 15426411)) (.spT (.lf 13486755 13486755) (.lf 14200096 15398703))) (.lf 20236037 20236037)) (.spT (.spC (.spT (.lf 13456707 13456707) (.lf 14154738 15346338)) (.spT (.lf 13426841 13426841) (.lf 14127065 15318665))) (.lf 20167119 20167119))) (.spC (.spT (.lf 25623389 25623389) (.lf 27120407 29442710)) (.spT (.lf 25547412 25547412) (.lf 27027936 29350239)))))) = true) := by sorry
