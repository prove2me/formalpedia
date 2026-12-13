-- Prove2me | Theorems.hex_e2.hex_fc.Thm_SymQStab_Half_Certificate_C2_B4_P01_g01
-- name    : SymQStab.Half.Certificate.C2_B4_P01_g01
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:53:26.037398+00:00
-- url     : https://prove2.me/theorems/e2fcbed9-a4ba-5865-b0c1-ea1c6081fd54
-- title:
--   Exact Check 2 witness trees for B4 P01, group 2
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed dyadic boxes of the two-point inequality (Appendix F.3). The equalities give the leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C2_B4_P01.lean#L103-L106

import Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C2_B4_P01_g01 :
    (evalC2Tree fn3c_B4 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423208062556914926766152002232646, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408450, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))))) = true) := by sorry
