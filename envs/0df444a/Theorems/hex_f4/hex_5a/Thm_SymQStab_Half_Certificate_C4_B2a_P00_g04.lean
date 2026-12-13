-- Prove2me | Theorems.hex_f4.hex_5a.Thm_SymQStab_Half_Certificate_C4_B2a_P00_g04
-- name    : SymQStab.Half.Certificate.C4_B2a_P00_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:55.23365+00:00
-- url     : https://prove2.me/theorems/f45acb12-d2b2-5e2e-9099-797a2a94f483
-- title:
--   Exact Check 4 witness trees for B2a P00, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B2a_P00.lean#L856-L959

import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

theorem SymQStab.Half.Certificate.C4_B2a_P00_g04 :
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9720027 11251687) (.lf 9720027 11204226)) (.lf 11849176 13658551)) (.spT (.lf 9696377 11130600) (.lf 11820346 13623955))) (.lf 20351360 23457354)) (.spT (.spC (.spT (.spC (.lf 9677444 11110179) (.lf 9677444 11110179)) (.lf 11797265 13598664)) (.spT (.spC (.lf 9658579 11086284) (.spT (.lf 9244333 9244333) (.lf 9639715 11105148))) (.lf 11774268 13569918))) (.lf 20291824 23380300))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9229883 9229883) (.lf 9630347 11094228)) (.spT (.lf 9215492 9215492) (.lf 9620933 11075400))) (.lf 11751328 13535368)) (.spT (.spC (.spT (.lf 9201159 9201159) (.lf 9602161 11059671)) (.spT (.lf 9186884 9186884) (.lf 9588081 11045591))) (.lf 11716933 13512439))) (.lf 20232530 23311351)) (.spT (.spC (.spT (.spC (.spT (.lf 9172666 9172666) (.lf 9578729 11027424)) (.spT (.lf 9158506 9158506) (.lf 9564671 11013366))) (.lf 11699778 13481288)) (.spT (.spC (.spT (.lf 9144403 9144403) (.lf 9551754 10997564)) (.spT (.lf 9130357 9130357) (.lf 9542435 10983586))) (.lf 11688342 13458414))) (.lf 20183158 23307145)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9116367 9116367) (.lf 9528561 10967524)) (.spT (.lf 9102432 9102432) (.lf 9514623 10953586))) (.lf 11654275 13421202)) (.spT (.spC (.spT (.lf 9088554 9088554) (.lf 9505277 10939180)) (.spT (.lf 9074730 9074730) (.lf 9491367 10925270))) (.lf 11631469 13392693))) (.lf 20186445 23246323)) (.spT (.spC (.spT (.spC (.spT (.lf 9060961 9060961) (.lf 9477881 10908804)) (.spT (.lf 9047247 9047247) (.lf 9468626 10894920))) (.lf 11609271 13362262)) (.spT (.spC (.spT (.lf 9033588 9033588) (.lf 9454787 10881878)) (.spT (.lf 9019982 9019982) (.lf 9445554 10863411))) (.lf 11580983 13333975))) (.lf 20137210 23242021))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9006429 9006429) (.lf 9427018 10851447)) (.spT (.lf 8992930 8992930) (.lf 9417803 10837624))) (.lf 11558257 13303340)) (.spT (.spC (.spT (.lf 8979484 8979484) (.lf 9408713 10820893)) (.spT (.lf 8966091 8966091) (.lf 9390319 10802499))) (.lf 11535814 13280896))) (.lf 20140013 23165565)) (.spT (.spC (.spT (.spC (.spT (.lf 8952750 8952750) (.lf 9381581 10792260)) (.spT (.lf 8939461 8939461) (.lf 9372420 10778517))) (.lf 11518872 13257856)) (.spT (.spC (.spT (.lf 8926224 8926224) (.lf 9359137 10768008)) (.spT (.lf 8913038 8913038) (.lf 9345454 10749765))) (.lf 11496484 13224273))) (.lf 20090891 23107221))))) = true) := by sorry
