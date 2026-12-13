-- Prove2me | Theorems.hex_f4.hex_d9.Thm_SymQStab_Half_Certificate_C4_B4_P00_g04
-- name    : SymQStab.Half.Certificate.C4_B4_P00_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:47:04.462034+00:00
-- url     : https://prove2.me/theorems/f4d9a466-3335-5deb-8f94-27bfd7c6d4e2
-- title:
--   Exact Check 4 witness trees for B4 P00, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B4_P00.lean#L871-L899

import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

theorem SymQStab.Half.Certificate.C4_B4_P00_g04 :
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 318016034 462510805) (.lf 318016034 462510805)) (.lf 376907892 555265481)) (.spT (.lf 322900986 464584482) (.lf 383585394 558233260))) (.spC (.spT (.lf 328747911 467627488) (.lf 389627154 562751305)) (.spT (.lf 332873321 471370901) (.lf 396351489 567362277)))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 613039512 944168252) (.lf 613039512 944168252)) (.lf 723217120 1144748001)) (.spT (.spC (.lf 633310211 958237311) (.lf 633310211 958237311)) (.lf 750589880 1163476731))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1162557186 2002552451) (.lf 1162557186 2002552451)) (.lf 1365204769 2461175927)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) := by sorry
