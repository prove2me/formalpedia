-- Prove2me | solution 1 for Couret.Certificate.separating_words_checked
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:52:18.331641+00:00
-- url     : https://prove2.me/submissions/933ee44b-7433-4e4a-b85f-929c4ac4e86f

import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Std
import Theorems.hex_ba.hex_8c.Thm_Couret_Certificate_class_row_0
import Theorems.hex_94.hex_24.Thm_Couret_Certificate_class_row_1
import Theorems.hex_64.hex_05.Thm_Couret_Certificate_class_row_10
import Theorems.hex_01.hex_83.Thm_Couret_Certificate_class_row_100
import Theorems.hex_9b.hex_1f.Thm_Couret_Certificate_class_row_11
import Theorems.hex_ad.hex_75.Thm_Couret_Certificate_class_row_12
import Theorems.hex_f6.hex_31.Thm_Couret_Certificate_class_row_13
import Theorems.hex_0d.hex_86.Thm_Couret_Certificate_class_row_14
import Theorems.hex_89.hex_9b.Thm_Couret_Certificate_class_row_15
import Theorems.hex_d5.hex_63.Thm_Couret_Certificate_class_row_16
import Theorems.hex_95.hex_7c.Thm_Couret_Certificate_class_row_17
import Theorems.hex_4c.hex_b1.Thm_Couret_Certificate_class_row_18
import Theorems.hex_43.hex_d5.Thm_Couret_Certificate_class_row_19
import Theorems.hex_88.hex_13.Thm_Couret_Certificate_class_row_2
import Theorems.hex_85.hex_7a.Thm_Couret_Certificate_class_row_20
import Theorems.hex_55.hex_47.Thm_Couret_Certificate_class_row_21
import Theorems.hex_50.hex_51.Thm_Couret_Certificate_class_row_22
import Theorems.hex_9f.hex_48.Thm_Couret_Certificate_class_row_23
import Theorems.hex_49.hex_be.Thm_Couret_Certificate_class_row_24
import Theorems.hex_0c.hex_c9.Thm_Couret_Certificate_class_row_25
import Theorems.hex_53.hex_9c.Thm_Couret_Certificate_class_row_26
import Theorems.hex_cf.hex_60.Thm_Couret_Certificate_class_row_27
import Theorems.hex_00.hex_d7.Thm_Couret_Certificate_class_row_28
import Theorems.hex_61.hex_38.Thm_Couret_Certificate_class_row_29
import Theorems.hex_fc.hex_d0.Thm_Couret_Certificate_class_row_3
import Theorems.hex_16.hex_c1.Thm_Couret_Certificate_class_row_30
import Theorems.hex_5e.hex_e0.Thm_Couret_Certificate_class_row_31
import Theorems.hex_b2.hex_16.Thm_Couret_Certificate_class_row_32
import Theorems.hex_e9.hex_56.Thm_Couret_Certificate_class_row_33
import Theorems.hex_2d.hex_04.Thm_Couret_Certificate_class_row_34
import Theorems.hex_2e.hex_c4.Thm_Couret_Certificate_class_row_35
import Theorems.hex_66.hex_1e.Thm_Couret_Certificate_class_row_36
import Theorems.hex_7d.hex_13.Thm_Couret_Certificate_class_row_37
import Theorems.hex_b5.hex_0c.Thm_Couret_Certificate_class_row_38
import Theorems.hex_c6.hex_8e.Thm_Couret_Certificate_class_row_39
import Theorems.hex_44.hex_6c.Thm_Couret_Certificate_class_row_4
import Theorems.hex_28.hex_d9.Thm_Couret_Certificate_class_row_40
import Theorems.hex_d8.hex_68.Thm_Couret_Certificate_class_row_41
import Theorems.hex_69.hex_f8.Thm_Couret_Certificate_class_row_42
import Theorems.hex_06.hex_1f.Thm_Couret_Certificate_class_row_43
import Theorems.hex_58.hex_d6.Thm_Couret_Certificate_class_row_44
import Theorems.hex_3a.hex_5d.Thm_Couret_Certificate_class_row_45
import Theorems.hex_0c.hex_ff.Thm_Couret_Certificate_class_row_46
import Theorems.hex_ef.hex_9a.Thm_Couret_Certificate_class_row_47
import Theorems.hex_ed.hex_1d.Thm_Couret_Certificate_class_row_48
import Theorems.hex_5c.hex_74.Thm_Couret_Certificate_class_row_49
import Theorems.hex_ce.hex_c9.Thm_Couret_Certificate_class_row_5
import Theorems.hex_c0.hex_c9.Thm_Couret_Certificate_class_row_50
import Theorems.hex_f9.hex_26.Thm_Couret_Certificate_class_row_51
import Theorems.hex_22.hex_74.Thm_Couret_Certificate_class_row_52
import Theorems.hex_82.hex_f6.Thm_Couret_Certificate_class_row_53
import Theorems.hex_36.hex_00.Thm_Couret_Certificate_class_row_54
import Theorems.hex_61.hex_a4.Thm_Couret_Certificate_class_row_55
import Theorems.hex_a8.hex_d7.Thm_Couret_Certificate_class_row_56
import Theorems.hex_5e.hex_1e.Thm_Couret_Certificate_class_row_57
import Theorems.hex_3d.hex_b6.Thm_Couret_Certificate_class_row_58
import Theorems.hex_a6.hex_c6.Thm_Couret_Certificate_class_row_59
import Theorems.hex_dc.hex_59.Thm_Couret_Certificate_class_row_6
import Theorems.hex_46.hex_0f.Thm_Couret_Certificate_class_row_60
import Theorems.hex_cf.hex_0f.Thm_Couret_Certificate_class_row_61
import Theorems.hex_ef.hex_22.Thm_Couret_Certificate_class_row_62
import Theorems.hex_fe.hex_72.Thm_Couret_Certificate_class_row_63
import Theorems.hex_81.hex_01.Thm_Couret_Certificate_class_row_64
import Theorems.hex_27.hex_c8.Thm_Couret_Certificate_class_row_65
import Theorems.hex_30.hex_2d.Thm_Couret_Certificate_class_row_66
import Theorems.hex_b7.hex_94.Thm_Couret_Certificate_class_row_67
import Theorems.hex_5a.hex_b5.Thm_Couret_Certificate_class_row_68
import Theorems.hex_11.hex_c4.Thm_Couret_Certificate_class_row_69
import Theorems.hex_71.hex_49.Thm_Couret_Certificate_class_row_7
import Theorems.hex_c1.hex_ad.Thm_Couret_Certificate_class_row_70
import Theorems.hex_3d.hex_c7.Thm_Couret_Certificate_class_row_71
import Theorems.hex_43.hex_fd.Thm_Couret_Certificate_class_row_72
import Theorems.hex_d5.hex_26.Thm_Couret_Certificate_class_row_73
import Theorems.hex_aa.hex_4d.Thm_Couret_Certificate_class_row_74
import Theorems.hex_95.hex_9e.Thm_Couret_Certificate_class_row_75
import Theorems.hex_15.hex_26.Thm_Couret_Certificate_class_row_76
import Theorems.hex_63.hex_02.Thm_Couret_Certificate_class_row_77
import Theorems.hex_3f.hex_f5.Thm_Couret_Certificate_class_row_78
import Theorems.hex_79.hex_af.Thm_Couret_Certificate_class_row_79
import Theorems.hex_fb.hex_20.Thm_Couret_Certificate_class_row_8
import Theorems.hex_b6.hex_c8.Thm_Couret_Certificate_class_row_80
import Theorems.hex_76.hex_df.Thm_Couret_Certificate_class_row_81
import Theorems.hex_84.hex_ea.Thm_Couret_Certificate_class_row_82
import Theorems.hex_c4.hex_2e.Thm_Couret_Certificate_class_row_83
import Theorems.hex_60.hex_ba.Thm_Couret_Certificate_class_row_84
import Theorems.hex_77.hex_11.Thm_Couret_Certificate_class_row_85
import Theorems.hex_c0.hex_a8.Thm_Couret_Certificate_class_row_86
import Theorems.hex_0a.hex_aa.Thm_Couret_Certificate_class_row_87
import Theorems.hex_e6.hex_86.Thm_Couret_Certificate_class_row_88
import Theorems.hex_c2.hex_e6.Thm_Couret_Certificate_class_row_89
import Theorems.hex_60.hex_c8.Thm_Couret_Certificate_class_row_9
import Theorems.hex_dd.hex_09.Thm_Couret_Certificate_class_row_90
import Theorems.hex_13.hex_03.Thm_Couret_Certificate_class_row_91
import Theorems.hex_0d.hex_10.Thm_Couret_Certificate_class_row_92
import Theorems.hex_a1.hex_12.Thm_Couret_Certificate_class_row_93
import Theorems.hex_11.hex_32.Thm_Couret_Certificate_class_row_94
import Theorems.hex_9b.hex_84.Thm_Couret_Certificate_class_row_95
import Theorems.hex_f9.hex_c7.Thm_Couret_Certificate_class_row_96
import Theorems.hex_8a.hex_11.Thm_Couret_Certificate_class_row_97
import Theorems.hex_ca.hex_f5.Thm_Couret_Certificate_class_row_98
import Theorems.hex_4a.hex_ab.Thm_Couret_Certificate_class_row_99
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
import Definitions.hex_79.hex_02.Def_Couret_CertificateData_653c7a96c17c
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace Couret
namespace Certificate



theorem all_class_facts : ∀ c : ClassId, ClassFacts c := by
  exact (Fin.cases (class_row_0) (Fin.cases (class_row_1) (Fin.cases (class_row_2) (Fin.cases (class_row_3) (Fin.cases (class_row_4) (Fin.cases (class_row_5) (Fin.cases (class_row_6) (Fin.cases (class_row_7) (Fin.cases (class_row_8) (Fin.cases (class_row_9) (Fin.cases (class_row_10) (Fin.cases (class_row_11) (Fin.cases (class_row_12) (Fin.cases (class_row_13) (Fin.cases (class_row_14) (Fin.cases (class_row_15) (Fin.cases (class_row_16) (Fin.cases (class_row_17) (Fin.cases (class_row_18) (Fin.cases (class_row_19) (Fin.cases (class_row_20) (Fin.cases (class_row_21) (Fin.cases (class_row_22) (Fin.cases (class_row_23) (Fin.cases (class_row_24) (Fin.cases (class_row_25) (Fin.cases (class_row_26) (Fin.cases (class_row_27) (Fin.cases (class_row_28) (Fin.cases (class_row_29) (Fin.cases (class_row_30) (Fin.cases (class_row_31) (Fin.cases (class_row_32) (Fin.cases (class_row_33) (Fin.cases (class_row_34) (Fin.cases (class_row_35) (Fin.cases (class_row_36) (Fin.cases (class_row_37) (Fin.cases (class_row_38) (Fin.cases (class_row_39) (Fin.cases (class_row_40) (Fin.cases (class_row_41) (Fin.cases (class_row_42) (Fin.cases (class_row_43) (Fin.cases (class_row_44) (Fin.cases (class_row_45) (Fin.cases (class_row_46) (Fin.cases (class_row_47) (Fin.cases (class_row_48) (Fin.cases (class_row_49) (Fin.cases (class_row_50) (Fin.cases (class_row_51) (Fin.cases (class_row_52) (Fin.cases (class_row_53) (Fin.cases (class_row_54) (Fin.cases (class_row_55) (Fin.cases (class_row_56) (Fin.cases (class_row_57) (Fin.cases (class_row_58) (Fin.cases (class_row_59) (Fin.cases (class_row_60) (Fin.cases (class_row_61) (Fin.cases (class_row_62) (Fin.cases (class_row_63) (Fin.cases (class_row_64) (Fin.cases (class_row_65) (Fin.cases (class_row_66) (Fin.cases (class_row_67) (Fin.cases (class_row_68) (Fin.cases (class_row_69) (Fin.cases (class_row_70) (Fin.cases (class_row_71) (Fin.cases (class_row_72) (Fin.cases (class_row_73) (Fin.cases (class_row_74) (Fin.cases (class_row_75) (Fin.cases (class_row_76) (Fin.cases (class_row_77) (Fin.cases (class_row_78) (Fin.cases (class_row_79) (Fin.cases (class_row_80) (Fin.cases (class_row_81) (Fin.cases (class_row_82) (Fin.cases (class_row_83) (Fin.cases (class_row_84) (Fin.cases (class_row_85) (Fin.cases (class_row_86) (Fin.cases (class_row_87) (Fin.cases (class_row_88) (Fin.cases (class_row_89) (Fin.cases (class_row_90) (Fin.cases (class_row_91) (Fin.cases (class_row_92) (Fin.cases (class_row_93) (Fin.cases (class_row_94) (Fin.cases (class_row_95) (Fin.cases (class_row_96) (Fin.cases (class_row_97) (Fin.cases (class_row_98) (Fin.cases (class_row_99) (Fin.cases (class_row_100) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))













theorem p2m_local_separating_words_checked (c d : ClassId) (h : c ≠ d) : quotientOutput (quotientRun c (separatingWord c d)) ≠ quotientOutput (quotientRun d (separatingWord c d)) := (all_class_facts c).2.2.2.1 d h



end Certificate
end Couret

theorem solution : ∀ (c d : Couret.Certificate.ClassId),
  @Ne.{1} Couret.Certificate.ClassId c d →
    @Ne.{1} Nat
      (Couret.Certificate.quotientOutput (Couret.Certificate.quotientRun c (Couret.Certificate.separatingWord c d)))
      (Couret.Certificate.quotientOutput (Couret.Certificate.quotientRun d (Couret.Certificate.separatingWord c d))) := @_root_.Couret.Certificate.p2m_local_separating_words_checked

