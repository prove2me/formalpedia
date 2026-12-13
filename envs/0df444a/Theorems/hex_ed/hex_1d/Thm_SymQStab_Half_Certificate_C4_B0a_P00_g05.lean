-- Prove2me | Theorems.hex_ed.hex_1d.Thm_SymQStab_Half_Certificate_C4_B0a_P00_g05
-- name    : SymQStab.Half.Certificate.C4_B0a_P00_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:15.360342+00:00
-- url     : https://prove2.me/theorems/ed1de149-5538-5d61-bc09-7fc6e2eae7b8
-- title:
--   Exact Check 4 witness trees for B0a P00, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0a_P00.lean#L836-L929

import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

theorem SymQStab.Half.Certificate.C4_B0a_P00_g05 :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13403327 13403327) (.lf 15474304 15533577)) (.spT (.lf 13340451 13340451) (.lf 15414093 15473365))) (.lf 23897780 23897780)) (.spT (.spC (.spT (.lf 13278359 13278359) (.lf 15353970 15412798)) (.spT (.lf 13217035 13217035) (.lf 15294110 15360421))) (.lf 23785336 23785336))) (.spC (.spT (.spC (.spT (.lf 13156466 13156466) (.lf 15241136 15292829)) (.spT (.lf 13096637 13096637) (.lf 15174354 15233468))) (.lf 23675910 23675910)) (.spT (.spC (.spT (.lf 13037536 13037536) (.lf 15114307 15181063)) (.spT (.lf 12979149 12979149) (.lf 15062798 15122195))) (.lf 23569390 23569390)))) (.spC (.spC (.spT (.spC (.spT (.lf 12921462 12921462) (.lf 15004421 15061948)) (.spT (.lf 12864465 12864465) (.lf 14945867 15003394))) (.lf 23465670 23465670)) (.spT (.spC (.spT (.lf 12808143 12808143) (.lf 14900034 14951574)) (.spT (.lf 12752486 12752486) (.lf 14842085 14900869))) (.lf 23295920 23428195))) (.spC (.spT (.spC (.spT (.lf 12697481 12697481) (.lf 14791464 14852394)) (.spT (.lf 12643117 12643117) (.lf 14733853 14794784))) (.spC (.lf 23197005 23301144) (.lf 23197005 23301144))) (.spT (.spC (.spT (.lf 12589383 12589383) (.lf 14683549 14740531)) (.spT (.lf 12536268 12536268) (.lf 14633386 14690368))) (.spC (.lf 23083960 23243357) (.lf 23083960 23243357)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12483762 12483762) (.lf 14583028 14636095)) (.spT (.lf 12431853 12431853) (.lf 14526174 14579241))) (.spC (.lf 23023399 23127341) (.lf 23023399 23127341))) (.spT (.spC (.spT (.lf 12380532 12380532) (.lf 14482523 14532864)) (.spT (.lf 12329789 12329789) (.lf 14433095 14483435))) (.spC (.lf 22933639 23092323) (.lf 22963254 22963254)))) (.spC (.spT (.spC (.spT (.lf 12279614 12279614) (.lf 14380974 14438670)) (.spT (.lf 12229998 12229998) (.lf 16487966 16487966))) (.spC (.lf 22810579 22896226) (.spT (.lf 20745933 20745933) (.lf 22810579 22940778)))) (.spT (.spC (.spT (.lf 12180931 12180931) (.lf 16441185 16441185)) (.spT (.lf 12132404 12132404) (.lf 16394941 16394941))) (.spC (.spT (.lf 20701438 20701438) (.lf 22766082 22907641)) (.spT (.lf 20657477 20657477) (.lf 22721747 22852222)))))) (.spC (.spC (.spT (.spC (.spT (.lf 12084409 12084409) (.lf 16349224 16349224)) (.spT (.lf 12036936 12036936) (.lf 16304028 16304028))) (.spC (.spT (.lf 20614040 20614040) (.lf 22683123 22818604)) (.spT (.lf 20571119 20571119) (.lf 22627772 22763252)))) (.spT (.spC (.spT (.lf 11989978 11989978) (.lf 16259342 16259342)) (.spT (.lf 11943525 11943525) (.lf 16215158 16215158))) (.spC (.spT (.lf 20528705 20528705) (.lf 22605739 22729960)) (.spT (.lf 20486791 20486791) (.lf 22561673 22685895))))) (.spC (.spT (.spC (.spT (.lf 11897570 11897570) (.lf 16171469 16171469)) (.spT (.lf 11822385 11872394) (.lf 16128266 16128266))) (.spC (.spT (.lf 20445367 20445367) (.lf 22523148 22652785)) (.spT (.lf 20404427 20404427) (.lf 22479158 22608795)))) (.spT (.spC (.spT (.spC (.lf 11774165 11824347) (.lf 11774165 11824347)) (.lf 16085541 16085541)) (.spT (.spC (.lf 11733980 11784162) (.lf 11751558 11751558)) (.lf 16043288 16043288))) (.spC (.spT (.lf 20363961 20363961) (.lf 22435274 22556385)) (.spT (.lf 20323964 20323964) (.lf 22402442 22523553))))))) = true) := by sorry
