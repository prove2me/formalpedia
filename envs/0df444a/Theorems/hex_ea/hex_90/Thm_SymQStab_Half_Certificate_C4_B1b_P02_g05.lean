-- Prove2me | Theorems.hex_ea.hex_90.Thm_SymQStab_Half_Certificate_C4_B1b_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B1b_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:56.381837+00:00
-- url     : https://prove2.me/theorems/ea908e92-df46-5203-89c2-24826ea99d5f
-- title:
--   Exact Check 4 witness trees for B1b P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P02.lean#L821-L884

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

theorem SymQStab.Half.Certificate.C4_B1b_P02_g05 :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11270935 11270935) (.lf 12116375 13095385)) (.spT (.lf 11251628 11251628) (.lf 12104589 13071812))) (.lf 18027397 18027397)) (.spT (.spC (.spT (.lf 11232416 11232416) (.lf 12080982 13054722)) (.spT (.lf 11213296 11213296) (.lf 12069230 13037094))) (.lf 17995562 17995562))) (.spC (.spT (.lf 23440299 23440299) (.lf 25066535 27146015)) (.spT (.lf 23413736 23413736) (.lf 25042127 27121607)))) (.spT (.spC (.spT (.spC (.spT (.lf 11194270 11194270) (.lf 12045672 13015834)) (.spT (.lf 11175335 11175335) (.lf 12033943 12998241))) (.lf 17964086 17964086)) (.spT (.spC (.spT (.lf 11156491 11156491) (.lf 12010450 12974607)) (.spT (.lf 11137739 11137739) (.lf 11998744 12957048))) (.lf 17932963 17932963))) (.spC (.spT (.lf 23387521 23387521) (.lf 25038214 27097080)) (.spT (.lf 23361650 23361650) (.lf 25001465 27072581))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11119076 11119076) (.lf 11981912 12941635)) (.spT (.lf 11100503 11100503) (.lf 11964395 12918278))) (.lf 17902188 17902188)) (.spT (.spC (.spT (.lf 11082018 11082018) (.lf 11946946 12901973)) (.spT (.lf 11063622 11063622) (.lf 11929462 12884489))) (.lf 17871757 17871757))) (.spC (.spT (.lf 23336116 23336116) (.lf 24989454 27052359)) (.spT (.lf 23310916 23310916) (.lf 24952794 27015700)))) (.spT (.spC (.spT (.spC (.spT (.lf 11045313 11045313) (.lf 11917807 12862271)) (.spT (.lf 11027091 11027091) (.lf 11894552 12844830))) (.lf 17841665 17841665)) (.spT (.spC (.spT (.lf 11008956 11008956) (.lf 11882971 12826595)) (.spT (.lf 10990905 10990905) (.lf 11865564 12809188))) (.lf 17811906 17811906))) (.spC (.spT (.lf 23286043 23286043) (.lf 24952884 27002469)) (.spT (.lf 23261494 23261494) (.lf 24928504 26978089)))))) = true) := by sorry
