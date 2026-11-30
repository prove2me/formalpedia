-- Prove2me | solution 1 for Couret.Certificate.state_row_139
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:22:31.079772+00:00
-- url     : https://prove2.me/submissions/79e16be3-ee79-4f66-89f3-16766751f942

import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Std
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Couret
namespace Certificate







theorem p2m_local_state_row_139 : StateFacts 139 := by decide

end Certificate
end Couret

theorem solution : Couret.Certificate.StateFacts
  (@OfNat.ofNat.{0} Couret.Certificate.StateId (nat_lit 139)
    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 147) (instOfNatNat (nat_lit 147)))
      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 146) (instOfNatNat (nat_lit 146)))) (nat_lit 139))) := @_root_.Couret.Certificate.p2m_local_state_row_139

