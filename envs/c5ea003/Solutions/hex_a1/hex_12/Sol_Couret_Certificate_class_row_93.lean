-- Prove2me | solution 1 for Couret.Certificate.class_row_93
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:37:02.834867+00:00
-- url     : https://prove2.me/submissions/c8b6876f-2899-4c7b-b3c0-54d9fea1f526

import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Std
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Couret
namespace Certificate



theorem p2m_local_class_row_93 : ClassFacts 93 := by decide





end Certificate
end Couret

theorem solution : Couret.Certificate.ClassFacts
  (@OfNat.ofNat.{0} Couret.Certificate.ClassId (nat_lit 93)
    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))
      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (nat_lit 93))) := @_root_.Couret.Certificate.p2m_local_class_row_93

