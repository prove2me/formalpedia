-- Prove2me | Theorems.hex_f7.hex_0a.Thm_SymQStab_Half_Certificate_C4_B0d_P07_g04
-- name    : SymQStab.Half.Certificate.C4_B0d_P07_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:29.06869+00:00
-- url     : https://prove2.me/theorems/f70a098e-f45a-570e-adf3-017134761de8
-- title:
--   Exact Check 4 witness trees for B0d P07, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d_P07.lean#L856-L929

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

theorem SymQStab.Half.Certificate.C4_B0d_P07_g04 :
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15404382 15404382) (.lf 16407627 16910304)) (.spT (.lf 15393235 15393235) (.lf 16399619 16902297))) (.lf 21761484 21761484)) (.spT (.spC (.spT (.lf 15382119 15382119) (.lf 16383666 16886503)) (.spT (.lf 15371033 15371033) (.lf 16375674 16878511))) (.lf 21741497 21741497))) (.spC (.spT (.lf 26851627 26851627) (.lf 28909213 29820484)) (.spT (.lf 26833438 26833438) (.lf 28880954 29792224)))) (.spT (.spT (.spC (.spC (.spT (.lf 15359978 15359978) (.lf 16367651 16861697)) (.spT (.lf 15348953 15348953) (.lf 16359663 16853709))) (.spT (.lf 15332472 15332472) (.lf 16343718 16837780))) (.lf 21711772 21711772)) (.spT (.lf 26806428 26806428) (.lf 28895104 29822698)))) (.spT (.spC (.spT (.spC (.spT (.lf 15310602 15310602) (.lf 16319824 16811850)) (.spT (.lf 15288852 15288852) (.lf 16303894 16795921))) (.lf 21672607 21672607)) (.spT (.spC (.spT (.lf 15267221 15267221) (.lf 16280031 16772217)) (.spT (.lf 15245706 15245706) (.lf 16264132 16748369))) (.lf 21633972 21633972))) (.spC (.spT (.lf 26770923 26770923) (.lf 28838779 29737846)) (.spT (.lf 26735990 26735990) (.lf 28810616 29709683))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15224309 15224309) (.lf 16248249 16730660)) (.spT (.lf 15203027 15203027) (.lf 16216514 16698925))) (.lf 21595859 21595859)) (.spT (.spC (.spT (.lf 15181861 15181861) (.lf 16200678 16689950)) (.spT (.lf 15160809 15160809) (.lf 16184842 16658277))) (.lf 21558261 21558261))) (.spC (.spT (.lf 26701623 26701623) (.lf 28768412 29669418)) (.spT (.lf 26667813 26667813) (.lf 28754372 29641338)))) (.spT (.spC (.spT (.spC (.spT (.lf 15139870 15139870) (.lf 16159217 16646670)) (.spT (.lf 15119044 15119044) (.lf 16143482 16623069))) (.lf 21521170 21521170)) (.spT (.spC (.spT (.lf 15098330 15098330) (.lf 16127625 16606099)) (.spT (.lf 15077727 15077727) (.lf 16096218 16574692))) (.lf 21484581 21484581))) (.spC (.spT (.lf 26634552 26634552) (.lf 28712292 29601225)) (.spT (.lf 26601834 26601834) (.lf 28684294 29573227)))))) = true) := by sorry
