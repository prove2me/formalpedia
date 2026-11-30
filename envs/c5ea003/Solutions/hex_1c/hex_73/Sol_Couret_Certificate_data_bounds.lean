-- Prove2me | solution 1 for Couret.Certificate.data_bounds
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:50:03.500676+00:00
-- url     : https://prove2.me/submissions/22ee325f-6669-4083-87da-dcf52a8d6cc4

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
import Theorems.hex_2e.hex_c2.Thm_Couret_Certificate_state_row_0
import Theorems.hex_6c.hex_ee.Thm_Couret_Certificate_state_row_1
import Theorems.hex_dd.hex_c8.Thm_Couret_Certificate_state_row_10
import Theorems.hex_91.hex_26.Thm_Couret_Certificate_state_row_100
import Theorems.hex_1e.hex_c6.Thm_Couret_Certificate_state_row_101
import Theorems.hex_64.hex_e7.Thm_Couret_Certificate_state_row_102
import Theorems.hex_0e.hex_a2.Thm_Couret_Certificate_state_row_103
import Theorems.hex_7f.hex_95.Thm_Couret_Certificate_state_row_104
import Theorems.hex_3f.hex_df.Thm_Couret_Certificate_state_row_105
import Theorems.hex_71.hex_93.Thm_Couret_Certificate_state_row_106
import Theorems.hex_c1.hex_94.Thm_Couret_Certificate_state_row_107
import Theorems.hex_75.hex_6b.Thm_Couret_Certificate_state_row_108
import Theorems.hex_ec.hex_27.Thm_Couret_Certificate_state_row_109
import Theorems.hex_d7.hex_00.Thm_Couret_Certificate_state_row_11
import Theorems.hex_f3.hex_66.Thm_Couret_Certificate_state_row_110
import Theorems.hex_5f.hex_99.Thm_Couret_Certificate_state_row_111
import Theorems.hex_80.hex_9e.Thm_Couret_Certificate_state_row_112
import Theorems.hex_51.hex_c8.Thm_Couret_Certificate_state_row_113
import Theorems.hex_e0.hex_f7.Thm_Couret_Certificate_state_row_114
import Theorems.hex_48.hex_a6.Thm_Couret_Certificate_state_row_115
import Theorems.hex_8d.hex_d2.Thm_Couret_Certificate_state_row_116
import Theorems.hex_59.hex_6d.Thm_Couret_Certificate_state_row_117
import Theorems.hex_94.hex_90.Thm_Couret_Certificate_state_row_118
import Theorems.hex_68.hex_13.Thm_Couret_Certificate_state_row_119
import Theorems.hex_b1.hex_56.Thm_Couret_Certificate_state_row_12
import Theorems.hex_24.hex_8e.Thm_Couret_Certificate_state_row_120
import Theorems.hex_51.hex_12.Thm_Couret_Certificate_state_row_121
import Theorems.hex_fe.hex_9b.Thm_Couret_Certificate_state_row_122
import Theorems.hex_3b.hex_14.Thm_Couret_Certificate_state_row_123
import Theorems.hex_b3.hex_55.Thm_Couret_Certificate_state_row_124
import Theorems.hex_14.hex_22.Thm_Couret_Certificate_state_row_125
import Theorems.hex_9b.hex_ca.Thm_Couret_Certificate_state_row_126
import Theorems.hex_44.hex_12.Thm_Couret_Certificate_state_row_127
import Theorems.hex_22.hex_fe.Thm_Couret_Certificate_state_row_128
import Theorems.hex_b0.hex_5b.Thm_Couret_Certificate_state_row_129
import Theorems.hex_9f.hex_87.Thm_Couret_Certificate_state_row_13
import Theorems.hex_71.hex_6f.Thm_Couret_Certificate_state_row_130
import Theorems.hex_46.hex_71.Thm_Couret_Certificate_state_row_131
import Theorems.hex_37.hex_26.Thm_Couret_Certificate_state_row_132
import Theorems.hex_6e.hex_d6.Thm_Couret_Certificate_state_row_133
import Theorems.hex_9f.hex_fa.Thm_Couret_Certificate_state_row_134
import Theorems.hex_4a.hex_d4.Thm_Couret_Certificate_state_row_135
import Theorems.hex_97.hex_07.Thm_Couret_Certificate_state_row_136
import Theorems.hex_83.hex_27.Thm_Couret_Certificate_state_row_137
import Theorems.hex_ca.hex_27.Thm_Couret_Certificate_state_row_138
import Theorems.hex_3b.hex_69.Thm_Couret_Certificate_state_row_139
import Theorems.hex_c8.hex_cf.Thm_Couret_Certificate_state_row_14
import Theorems.hex_53.hex_d9.Thm_Couret_Certificate_state_row_140
import Theorems.hex_53.hex_5c.Thm_Couret_Certificate_state_row_141
import Theorems.hex_97.hex_d2.Thm_Couret_Certificate_state_row_142
import Theorems.hex_6b.hex_c0.Thm_Couret_Certificate_state_row_143
import Theorems.hex_b7.hex_9c.Thm_Couret_Certificate_state_row_144
import Theorems.hex_0f.hex_7d.Thm_Couret_Certificate_state_row_145
import Theorems.hex_4f.hex_20.Thm_Couret_Certificate_state_row_146
import Theorems.hex_eb.hex_67.Thm_Couret_Certificate_state_row_15
import Theorems.hex_b8.hex_8b.Thm_Couret_Certificate_state_row_16
import Theorems.hex_73.hex_8b.Thm_Couret_Certificate_state_row_17
import Theorems.hex_0e.hex_4c.Thm_Couret_Certificate_state_row_18
import Theorems.hex_74.hex_ef.Thm_Couret_Certificate_state_row_19
import Theorems.hex_7a.hex_9f.Thm_Couret_Certificate_state_row_2
import Theorems.hex_f2.hex_a7.Thm_Couret_Certificate_state_row_20
import Theorems.hex_44.hex_ab.Thm_Couret_Certificate_state_row_21
import Theorems.hex_6f.hex_ab.Thm_Couret_Certificate_state_row_22
import Theorems.hex_81.hex_ac.Thm_Couret_Certificate_state_row_23
import Theorems.hex_86.hex_56.Thm_Couret_Certificate_state_row_24
import Theorems.hex_f7.hex_4a.Thm_Couret_Certificate_state_row_25
import Theorems.hex_fe.hex_0d.Thm_Couret_Certificate_state_row_26
import Theorems.hex_95.hex_c7.Thm_Couret_Certificate_state_row_27
import Theorems.hex_b4.hex_ec.Thm_Couret_Certificate_state_row_28
import Theorems.hex_44.hex_fa.Thm_Couret_Certificate_state_row_29
import Theorems.hex_88.hex_f7.Thm_Couret_Certificate_state_row_3
import Theorems.hex_06.hex_3e.Thm_Couret_Certificate_state_row_30
import Theorems.hex_85.hex_b6.Thm_Couret_Certificate_state_row_31
import Theorems.hex_4c.hex_e3.Thm_Couret_Certificate_state_row_32
import Theorems.hex_21.hex_91.Thm_Couret_Certificate_state_row_33
import Theorems.hex_a7.hex_d1.Thm_Couret_Certificate_state_row_34
import Theorems.hex_35.hex_76.Thm_Couret_Certificate_state_row_35
import Theorems.hex_cc.hex_ac.Thm_Couret_Certificate_state_row_36
import Theorems.hex_e4.hex_0c.Thm_Couret_Certificate_state_row_37
import Theorems.hex_e2.hex_33.Thm_Couret_Certificate_state_row_38
import Theorems.hex_cc.hex_e2.Thm_Couret_Certificate_state_row_39
import Theorems.hex_6e.hex_4f.Thm_Couret_Certificate_state_row_4
import Theorems.hex_96.hex_5e.Thm_Couret_Certificate_state_row_40
import Theorems.hex_d8.hex_12.Thm_Couret_Certificate_state_row_41
import Theorems.hex_dd.hex_18.Thm_Couret_Certificate_state_row_42
import Theorems.hex_e3.hex_18.Thm_Couret_Certificate_state_row_43
import Theorems.hex_38.hex_9e.Thm_Couret_Certificate_state_row_44
import Theorems.hex_99.hex_0d.Thm_Couret_Certificate_state_row_45
import Theorems.hex_96.hex_67.Thm_Couret_Certificate_state_row_46
import Theorems.hex_39.hex_4e.Thm_Couret_Certificate_state_row_47
import Theorems.hex_87.hex_28.Thm_Couret_Certificate_state_row_48
import Theorems.hex_c3.hex_cf.Thm_Couret_Certificate_state_row_49
import Theorems.hex_22.hex_d4.Thm_Couret_Certificate_state_row_5
import Theorems.hex_82.hex_50.Thm_Couret_Certificate_state_row_50
import Theorems.hex_d3.hex_c4.Thm_Couret_Certificate_state_row_51
import Theorems.hex_f1.hex_d0.Thm_Couret_Certificate_state_row_52
import Theorems.hex_f7.hex_90.Thm_Couret_Certificate_state_row_53
import Theorems.hex_2f.hex_0f.Thm_Couret_Certificate_state_row_54
import Theorems.hex_4d.hex_78.Thm_Couret_Certificate_state_row_55
import Theorems.hex_10.hex_b0.Thm_Couret_Certificate_state_row_56
import Theorems.hex_38.hex_da.Thm_Couret_Certificate_state_row_57
import Theorems.hex_70.hex_c2.Thm_Couret_Certificate_state_row_58
import Theorems.hex_f0.hex_7a.Thm_Couret_Certificate_state_row_59
import Theorems.hex_c4.hex_7a.Thm_Couret_Certificate_state_row_6
import Theorems.hex_dd.hex_ee.Thm_Couret_Certificate_state_row_60
import Theorems.hex_3f.hex_a8.Thm_Couret_Certificate_state_row_61
import Theorems.hex_1a.hex_b5.Thm_Couret_Certificate_state_row_62
import Theorems.hex_46.hex_48.Thm_Couret_Certificate_state_row_63
import Theorems.hex_25.hex_ef.Thm_Couret_Certificate_state_row_64
import Theorems.hex_50.hex_35.Thm_Couret_Certificate_state_row_65
import Theorems.hex_31.hex_2f.Thm_Couret_Certificate_state_row_66
import Theorems.hex_ae.hex_b1.Thm_Couret_Certificate_state_row_67
import Theorems.hex_37.hex_95.Thm_Couret_Certificate_state_row_68
import Theorems.hex_f3.hex_4e.Thm_Couret_Certificate_state_row_69
import Theorems.hex_40.hex_55.Thm_Couret_Certificate_state_row_7
import Theorems.hex_8e.hex_ec.Thm_Couret_Certificate_state_row_70
import Theorems.hex_10.hex_f6.Thm_Couret_Certificate_state_row_71
import Theorems.hex_74.hex_08.Thm_Couret_Certificate_state_row_72
import Theorems.hex_60.hex_e6.Thm_Couret_Certificate_state_row_73
import Theorems.hex_51.hex_88.Thm_Couret_Certificate_state_row_74
import Theorems.hex_93.hex_51.Thm_Couret_Certificate_state_row_75
import Theorems.hex_a0.hex_de.Thm_Couret_Certificate_state_row_76
import Theorems.hex_c6.hex_79.Thm_Couret_Certificate_state_row_77
import Theorems.hex_11.hex_98.Thm_Couret_Certificate_state_row_78
import Theorems.hex_d8.hex_50.Thm_Couret_Certificate_state_row_79
import Theorems.hex_e4.hex_8f.Thm_Couret_Certificate_state_row_8
import Theorems.hex_ee.hex_dc.Thm_Couret_Certificate_state_row_80
import Theorems.hex_f0.hex_af.Thm_Couret_Certificate_state_row_81
import Theorems.hex_36.hex_dd.Thm_Couret_Certificate_state_row_82
import Theorems.hex_a2.hex_ea.Thm_Couret_Certificate_state_row_83
import Theorems.hex_4a.hex_9d.Thm_Couret_Certificate_state_row_84
import Theorems.hex_84.hex_ae.Thm_Couret_Certificate_state_row_85
import Theorems.hex_47.hex_99.Thm_Couret_Certificate_state_row_86
import Theorems.hex_2a.hex_68.Thm_Couret_Certificate_state_row_87
import Theorems.hex_e7.hex_22.Thm_Couret_Certificate_state_row_88
import Theorems.hex_ac.hex_71.Thm_Couret_Certificate_state_row_89
import Theorems.hex_d3.hex_c5.Thm_Couret_Certificate_state_row_9
import Theorems.hex_90.hex_b1.Thm_Couret_Certificate_state_row_90
import Theorems.hex_44.hex_cf.Thm_Couret_Certificate_state_row_91
import Theorems.hex_70.hex_61.Thm_Couret_Certificate_state_row_92
import Theorems.hex_2a.hex_68.Thm_Couret_Certificate_state_row_93
import Theorems.hex_bd.hex_01.Thm_Couret_Certificate_state_row_94
import Theorems.hex_02.hex_0b.Thm_Couret_Certificate_state_row_95
import Theorems.hex_09.hex_14.Thm_Couret_Certificate_state_row_96
import Theorems.hex_a8.hex_0f.Thm_Couret_Certificate_state_row_97
import Theorems.hex_34.hex_48.Thm_Couret_Certificate_state_row_98
import Theorems.hex_c2.hex_af.Thm_Couret_Certificate_state_row_99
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

theorem all_state_facts : ∀ i : StateId, StateFacts i := by
  exact (Fin.cases (state_row_0) (Fin.cases (state_row_1) (Fin.cases (state_row_2) (Fin.cases (state_row_3) (Fin.cases (state_row_4) (Fin.cases (state_row_5) (Fin.cases (state_row_6) (Fin.cases (state_row_7) (Fin.cases (state_row_8) (Fin.cases (state_row_9) (Fin.cases (state_row_10) (Fin.cases (state_row_11) (Fin.cases (state_row_12) (Fin.cases (state_row_13) (Fin.cases (state_row_14) (Fin.cases (state_row_15) (Fin.cases (state_row_16) (Fin.cases (state_row_17) (Fin.cases (state_row_18) (Fin.cases (state_row_19) (Fin.cases (state_row_20) (Fin.cases (state_row_21) (Fin.cases (state_row_22) (Fin.cases (state_row_23) (Fin.cases (state_row_24) (Fin.cases (state_row_25) (Fin.cases (state_row_26) (Fin.cases (state_row_27) (Fin.cases (state_row_28) (Fin.cases (state_row_29) (Fin.cases (state_row_30) (Fin.cases (state_row_31) (Fin.cases (state_row_32) (Fin.cases (state_row_33) (Fin.cases (state_row_34) (Fin.cases (state_row_35) (Fin.cases (state_row_36) (Fin.cases (state_row_37) (Fin.cases (state_row_38) (Fin.cases (state_row_39) (Fin.cases (state_row_40) (Fin.cases (state_row_41) (Fin.cases (state_row_42) (Fin.cases (state_row_43) (Fin.cases (state_row_44) (Fin.cases (state_row_45) (Fin.cases (state_row_46) (Fin.cases (state_row_47) (Fin.cases (state_row_48) (Fin.cases (state_row_49) (Fin.cases (state_row_50) (Fin.cases (state_row_51) (Fin.cases (state_row_52) (Fin.cases (state_row_53) (Fin.cases (state_row_54) (Fin.cases (state_row_55) (Fin.cases (state_row_56) (Fin.cases (state_row_57) (Fin.cases (state_row_58) (Fin.cases (state_row_59) (Fin.cases (state_row_60) (Fin.cases (state_row_61) (Fin.cases (state_row_62) (Fin.cases (state_row_63) (Fin.cases (state_row_64) (Fin.cases (state_row_65) (Fin.cases (state_row_66) (Fin.cases (state_row_67) (Fin.cases (state_row_68) (Fin.cases (state_row_69) (Fin.cases (state_row_70) (Fin.cases (state_row_71) (Fin.cases (state_row_72) (Fin.cases (state_row_73) (Fin.cases (state_row_74) (Fin.cases (state_row_75) (Fin.cases (state_row_76) (Fin.cases (state_row_77) (Fin.cases (state_row_78) (Fin.cases (state_row_79) (Fin.cases (state_row_80) (Fin.cases (state_row_81) (Fin.cases (state_row_82) (Fin.cases (state_row_83) (Fin.cases (state_row_84) (Fin.cases (state_row_85) (Fin.cases (state_row_86) (Fin.cases (state_row_87) (Fin.cases (state_row_88) (Fin.cases (state_row_89) (Fin.cases (state_row_90) (Fin.cases (state_row_91) (Fin.cases (state_row_92) (Fin.cases (state_row_93) (Fin.cases (state_row_94) (Fin.cases (state_row_95) (Fin.cases (state_row_96) (Fin.cases (state_row_97) (Fin.cases (state_row_98) (Fin.cases (state_row_99) (Fin.cases (state_row_100) (Fin.cases (state_row_101) (Fin.cases (state_row_102) (Fin.cases (state_row_103) (Fin.cases (state_row_104) (Fin.cases (state_row_105) (Fin.cases (state_row_106) (Fin.cases (state_row_107) (Fin.cases (state_row_108) (Fin.cases (state_row_109) (Fin.cases (state_row_110) (Fin.cases (state_row_111) (Fin.cases (state_row_112) (Fin.cases (state_row_113) (Fin.cases (state_row_114) (Fin.cases (state_row_115) (Fin.cases (state_row_116) (Fin.cases (state_row_117) (Fin.cases (state_row_118) (Fin.cases (state_row_119) (Fin.cases (state_row_120) (Fin.cases (state_row_121) (Fin.cases (state_row_122) (Fin.cases (state_row_123) (Fin.cases (state_row_124) (Fin.cases (state_row_125) (Fin.cases (state_row_126) (Fin.cases (state_row_127) (Fin.cases (state_row_128) (Fin.cases (state_row_129) (Fin.cases (state_row_130) (Fin.cases (state_row_131) (Fin.cases (state_row_132) (Fin.cases (state_row_133) (Fin.cases (state_row_134) (Fin.cases (state_row_135) (Fin.cases (state_row_136) (Fin.cases (state_row_137) (Fin.cases (state_row_138) (Fin.cases (state_row_139) (Fin.cases (state_row_140) (Fin.cases (state_row_141) (Fin.cases (state_row_142) (Fin.cases (state_row_143) (Fin.cases (state_row_144) (Fin.cases (state_row_145) (Fin.cases (state_row_146) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem all_class_facts : ∀ c : ClassId, ClassFacts c := by
  exact (Fin.cases (class_row_0) (Fin.cases (class_row_1) (Fin.cases (class_row_2) (Fin.cases (class_row_3) (Fin.cases (class_row_4) (Fin.cases (class_row_5) (Fin.cases (class_row_6) (Fin.cases (class_row_7) (Fin.cases (class_row_8) (Fin.cases (class_row_9) (Fin.cases (class_row_10) (Fin.cases (class_row_11) (Fin.cases (class_row_12) (Fin.cases (class_row_13) (Fin.cases (class_row_14) (Fin.cases (class_row_15) (Fin.cases (class_row_16) (Fin.cases (class_row_17) (Fin.cases (class_row_18) (Fin.cases (class_row_19) (Fin.cases (class_row_20) (Fin.cases (class_row_21) (Fin.cases (class_row_22) (Fin.cases (class_row_23) (Fin.cases (class_row_24) (Fin.cases (class_row_25) (Fin.cases (class_row_26) (Fin.cases (class_row_27) (Fin.cases (class_row_28) (Fin.cases (class_row_29) (Fin.cases (class_row_30) (Fin.cases (class_row_31) (Fin.cases (class_row_32) (Fin.cases (class_row_33) (Fin.cases (class_row_34) (Fin.cases (class_row_35) (Fin.cases (class_row_36) (Fin.cases (class_row_37) (Fin.cases (class_row_38) (Fin.cases (class_row_39) (Fin.cases (class_row_40) (Fin.cases (class_row_41) (Fin.cases (class_row_42) (Fin.cases (class_row_43) (Fin.cases (class_row_44) (Fin.cases (class_row_45) (Fin.cases (class_row_46) (Fin.cases (class_row_47) (Fin.cases (class_row_48) (Fin.cases (class_row_49) (Fin.cases (class_row_50) (Fin.cases (class_row_51) (Fin.cases (class_row_52) (Fin.cases (class_row_53) (Fin.cases (class_row_54) (Fin.cases (class_row_55) (Fin.cases (class_row_56) (Fin.cases (class_row_57) (Fin.cases (class_row_58) (Fin.cases (class_row_59) (Fin.cases (class_row_60) (Fin.cases (class_row_61) (Fin.cases (class_row_62) (Fin.cases (class_row_63) (Fin.cases (class_row_64) (Fin.cases (class_row_65) (Fin.cases (class_row_66) (Fin.cases (class_row_67) (Fin.cases (class_row_68) (Fin.cases (class_row_69) (Fin.cases (class_row_70) (Fin.cases (class_row_71) (Fin.cases (class_row_72) (Fin.cases (class_row_73) (Fin.cases (class_row_74) (Fin.cases (class_row_75) (Fin.cases (class_row_76) (Fin.cases (class_row_77) (Fin.cases (class_row_78) (Fin.cases (class_row_79) (Fin.cases (class_row_80) (Fin.cases (class_row_81) (Fin.cases (class_row_82) (Fin.cases (class_row_83) (Fin.cases (class_row_84) (Fin.cases (class_row_85) (Fin.cases (class_row_86) (Fin.cases (class_row_87) (Fin.cases (class_row_88) (Fin.cases (class_row_89) (Fin.cases (class_row_90) (Fin.cases (class_row_91) (Fin.cases (class_row_92) (Fin.cases (class_row_93) (Fin.cases (class_row_94) (Fin.cases (class_row_95) (Fin.cases (class_row_96) (Fin.cases (class_row_97) (Fin.cases (class_row_98) (Fin.cases (class_row_99) (Fin.cases (class_row_100) (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))















theorem p2m_local_data_bounds : (∀ i : StateId, ∀ g : Symbol, nextNat i g < 147) ∧ (∀ i : StateId, classNat i < 101) ∧ (∀ c : ClassId, ∀ g : Symbol, quotientNextNat c g < 101) ∧ (∀ c : ClassId, representativeNat c < 147) := ⟨fun i => (all_state_facts i).1,fun i => (all_state_facts i).2.1,fun c => (all_class_facts c).1,fun c => (all_class_facts c).2.1⟩

end Certificate
end Couret

theorem solution : And
  (∀ (i : Couret.Certificate.StateId) (g : Couret.Certificate.Symbol),
    @LT.lt.{0} Nat instLTNat (Couret.Certificate.nextNat i g)
      (@OfNat.ofNat.{0} Nat (nat_lit 147) (instOfNatNat (nat_lit 147))))
  (And
    (∀ (i : Couret.Certificate.StateId),
      @LT.lt.{0} Nat instLTNat (Couret.Certificate.classNat i)
        (@OfNat.ofNat.{0} Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))
    (And
      (∀ (c : Couret.Certificate.ClassId) (g : Couret.Certificate.Symbol),
        @LT.lt.{0} Nat instLTNat (Couret.Certificate.quotientNextNat c g)
          (@OfNat.ofNat.{0} Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))
      (∀ (c : Couret.Certificate.ClassId),
        @LT.lt.{0} Nat instLTNat (Couret.Certificate.representativeNat c)
          (@OfNat.ofNat.{0} Nat (nat_lit 147) (instOfNatNat (nat_lit 147)))))) := @_root_.Couret.Certificate.p2m_local_data_bounds

