-- Prove2me | Theorems.hex_e5.hex_95.Thm_SymQStab_Half_Certificate_C4_B0c_P06_g04
-- name    : SymQStab.Half.Certificate.C4_B0c_P06_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:51.315413+00:00
-- url     : https://prove2.me/theorems/e5955cc7-60a9-58f7-ba6e-dad72c76f2d4
-- title:
--   Exact Check 4 witness trees for B0c P06, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0c_P06.lean#L686-L769

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem SymQStab.Half.Certificate.C4_B0c_P06_g04 :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 64047692 64047692) (.lf 68466761 70731946)) (.spT (.lf 63853438 63853438) (.lf 68299769 70498157))) (.spT (.lf 63568293 63568293) (.lf 67999965 70198352))) (.lf 89889546 93102413)) (.spT (.spC (.spT (.lf 63199352 63199352) (.lf 67603072 69806081)) (.spT (.lf 62842757 62842757) (.lf 67273622 69377796))) (.lf 90495296 90495296))) (.spC (.spT (.spC (.spT (.lf 62497977 62497977) (.lf 66924354 68989453)) (.spT (.lf 62164512 62164512) (.lf 66533364 68663628))) (.lf 89593573 89593573)) (.spT (.spC (.spT (.lf 61841892 61841892) (.lf 66209628 68279575)) (.spT (.lf 61529668 61529668) (.lf 65919517 67957230))) (.lf 88751611 88751611)))) (.spC (.spC (.spT (.spC (.spT (.lf 61227421 61227421) (.lf 65602165 67640050)) (.spT (.lf 60934751 60934751) (.lf 65282778 67320662))) (.lf 87964585 87964585)) (.spT (.spC (.spT (.lf 60651280 60651280) (.lf 64964509 67001012)) (.spT (.lf 60376650 60376650) (.lf 64647918 66652761))) (.lf 87228180 87228180))) (.spC (.spT (.spC (.spT (.lf 60110523 60110523) (.lf 64375323 66430487)) (.spT (.lf 59852575 59852575) (.lf 64124592 66148414))) (.lf 86538526 86538526)) (.spT (.spC (.spT (.lf 59602501 59602501) (.lf 63874592 65932512)) (.spT (.lf 59360010 59360010) (.lf 63625810 65652634))) (.lf 85892138 85892138))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59124826 59124826) (.lf 63369976 65400153)) (.spT (.lf 58896686 58896686) (.lf 63123040 65153217))) (.lf 85285876 85285876)) (.spT (.spC (.spT (.lf 58675340 58675340) (.lf 62876945 64879054)) (.spT (.lf 58460548 58460548) (.lf 62662348 64695113))) (.lf 84716898 84716898))) (.spC (.spT (.spC (.spT (.lf 58252085 58252085) (.lf 62418128 64423260)) (.spT (.lf 58049732 58049732) (.lf 62235441 64271021))) (.lf 84182626 84182626)) (.spT (.spC (.spT (.lf 57853283 57853283) (.lf 61992895 64000788)) (.spT (.lf 57662541 57662541) (.lf 61811453 63819345))) (.lf 83680718 83680718)))) (.spC (.spC (.spT (.spC (.spT (.lf 57477316 57477316) (.lf 61601810 63617325)) (.spT (.lf 57297429 57297429) (.lf 61421336 63466929))) (.lf 83209041 83209041)) (.spT (.spC (.spT (.lf 57122706 57122706) (.lf 61241814 63255042)) (.spT (.lf 56952984 56952984) (.lf 61032594 63045822))) (.lf 82765648 82765648))) (.spC (.spT (.spC (.spT (.lf 56788104 56788104) (.lf 60894517 62925313)) (.spT (.lf 56627915 56627915) (.lf 60716550 62747345))) (.lf 82348757 82348757)) (.spT (.spC (.spT (.lf 56472271 56472271) (.lf 60538727 62571545)) (.spT (.lf 56321034 56321034) (.lf 60391144 62423962))) (.lf 81956736 81956736)))))) = true) := by sorry
