-- Prove2me | solution 1 for Couret.InterIA.SingletonNecessity.mixedData_valid
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T21:13:07.128288+00:00
-- url     : https://prove2.me/submissions/3b819d56-d79a-495a-8560-8d59e5c47c9e

import Definitions.hex_8a.hex_d5.Def_Couret_MatchingCertificateData_656be71337d8
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Permutation
import Theorems.hex_af.hex_9a.Thm_Couret_InterIA_SingletonNecessity_mixedChunk0_valid
import Theorems.hex_42.hex_b1.Thm_Couret_InterIA_SingletonNecessity_mixedChunk10_valid
import Theorems.hex_ac.hex_78.Thm_Couret_InterIA_SingletonNecessity_mixedChunk11_valid
import Theorems.hex_54.hex_30.Thm_Couret_InterIA_SingletonNecessity_mixedChunk12_valid
import Theorems.hex_2d.hex_9c.Thm_Couret_InterIA_SingletonNecessity_mixedChunk13_valid
import Theorems.hex_42.hex_d9.Thm_Couret_InterIA_SingletonNecessity_mixedChunk14_valid
import Theorems.hex_7b.hex_cb.Thm_Couret_InterIA_SingletonNecessity_mixedChunk15_valid
import Theorems.hex_81.hex_1d.Thm_Couret_InterIA_SingletonNecessity_mixedChunk16_valid
import Theorems.hex_65.hex_f8.Thm_Couret_InterIA_SingletonNecessity_mixedChunk17_valid
import Theorems.hex_8f.hex_2b.Thm_Couret_InterIA_SingletonNecessity_mixedChunk18_valid
import Theorems.hex_b0.hex_a1.Thm_Couret_InterIA_SingletonNecessity_mixedChunk19_valid
import Theorems.hex_d3.hex_63.Thm_Couret_InterIA_SingletonNecessity_mixedChunk1_valid
import Theorems.hex_1b.hex_01.Thm_Couret_InterIA_SingletonNecessity_mixedChunk20_valid
import Theorems.hex_1f.hex_df.Thm_Couret_InterIA_SingletonNecessity_mixedChunk21_valid
import Theorems.hex_84.hex_1b.Thm_Couret_InterIA_SingletonNecessity_mixedChunk22_valid
import Theorems.hex_5a.hex_49.Thm_Couret_InterIA_SingletonNecessity_mixedChunk23_valid
import Theorems.hex_19.hex_0a.Thm_Couret_InterIA_SingletonNecessity_mixedChunk24_valid
import Theorems.hex_bf.hex_4a.Thm_Couret_InterIA_SingletonNecessity_mixedChunk25_valid
import Theorems.hex_93.hex_81.Thm_Couret_InterIA_SingletonNecessity_mixedChunk26_valid
import Theorems.hex_c6.hex_7b.Thm_Couret_InterIA_SingletonNecessity_mixedChunk27_valid
import Theorems.hex_db.hex_85.Thm_Couret_InterIA_SingletonNecessity_mixedChunk28_valid
import Theorems.hex_e0.hex_4e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk29_valid
import Theorems.hex_1f.hex_57.Thm_Couret_InterIA_SingletonNecessity_mixedChunk2_valid
import Theorems.hex_f2.hex_51.Thm_Couret_InterIA_SingletonNecessity_mixedChunk30_valid
import Theorems.hex_36.hex_03.Thm_Couret_InterIA_SingletonNecessity_mixedChunk31_valid
import Theorems.hex_f4.hex_09.Thm_Couret_InterIA_SingletonNecessity_mixedChunk32_valid
import Theorems.hex_8e.hex_87.Thm_Couret_InterIA_SingletonNecessity_mixedChunk33_valid
import Theorems.hex_c5.hex_9d.Thm_Couret_InterIA_SingletonNecessity_mixedChunk34_valid
import Theorems.hex_12.hex_64.Thm_Couret_InterIA_SingletonNecessity_mixedChunk35_valid
import Theorems.hex_2c.hex_3e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk36_valid
import Theorems.hex_0c.hex_25.Thm_Couret_InterIA_SingletonNecessity_mixedChunk37_valid
import Theorems.hex_2b.hex_a7.Thm_Couret_InterIA_SingletonNecessity_mixedChunk38_valid
import Theorems.hex_df.hex_da.Thm_Couret_InterIA_SingletonNecessity_mixedChunk39_valid
import Theorems.hex_01.hex_30.Thm_Couret_InterIA_SingletonNecessity_mixedChunk3_valid
import Theorems.hex_fc.hex_9d.Thm_Couret_InterIA_SingletonNecessity_mixedChunk40_valid
import Theorems.hex_59.hex_88.Thm_Couret_InterIA_SingletonNecessity_mixedChunk41_valid
import Theorems.hex_69.hex_24.Thm_Couret_InterIA_SingletonNecessity_mixedChunk42_valid
import Theorems.hex_38.hex_c4.Thm_Couret_InterIA_SingletonNecessity_mixedChunk43_valid
import Theorems.hex_36.hex_3d.Thm_Couret_InterIA_SingletonNecessity_mixedChunk44_valid
import Theorems.hex_cb.hex_09.Thm_Couret_InterIA_SingletonNecessity_mixedChunk45_valid
import Theorems.hex_2f.hex_a4.Thm_Couret_InterIA_SingletonNecessity_mixedChunk46_valid
import Theorems.hex_8a.hex_aa.Thm_Couret_InterIA_SingletonNecessity_mixedChunk47_valid
import Theorems.hex_80.hex_9c.Thm_Couret_InterIA_SingletonNecessity_mixedChunk48_valid
import Theorems.hex_f9.hex_42.Thm_Couret_InterIA_SingletonNecessity_mixedChunk49_valid
import Theorems.hex_f0.hex_ca.Thm_Couret_InterIA_SingletonNecessity_mixedChunk4_valid
import Theorems.hex_d9.hex_4f.Thm_Couret_InterIA_SingletonNecessity_mixedChunk50_valid
import Theorems.hex_47.hex_aa.Thm_Couret_InterIA_SingletonNecessity_mixedChunk51_valid
import Theorems.hex_dc.hex_f9.Thm_Couret_InterIA_SingletonNecessity_mixedChunk52_valid
import Theorems.hex_4b.hex_52.Thm_Couret_InterIA_SingletonNecessity_mixedChunk53_valid
import Theorems.hex_30.hex_bc.Thm_Couret_InterIA_SingletonNecessity_mixedChunk54_valid
import Theorems.hex_1f.hex_0e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk55_valid
import Theorems.hex_5c.hex_40.Thm_Couret_InterIA_SingletonNecessity_mixedChunk56_valid
import Theorems.hex_26.hex_a3.Thm_Couret_InterIA_SingletonNecessity_mixedChunk57_valid
import Theorems.hex_2d.hex_26.Thm_Couret_InterIA_SingletonNecessity_mixedChunk58_valid
import Theorems.hex_cf.hex_90.Thm_Couret_InterIA_SingletonNecessity_mixedChunk59_valid
import Theorems.hex_b9.hex_d4.Thm_Couret_InterIA_SingletonNecessity_mixedChunk5_valid
import Theorems.hex_7c.hex_1e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk60_valid
import Theorems.hex_3b.hex_bc.Thm_Couret_InterIA_SingletonNecessity_mixedChunk61_valid
import Theorems.hex_71.hex_93.Thm_Couret_InterIA_SingletonNecessity_mixedChunk62_valid
import Theorems.hex_10.hex_db.Thm_Couret_InterIA_SingletonNecessity_mixedChunk63_valid
import Theorems.hex_1a.hex_85.Thm_Couret_InterIA_SingletonNecessity_mixedChunk64_valid
import Theorems.hex_7e.hex_39.Thm_Couret_InterIA_SingletonNecessity_mixedChunk65_valid
import Theorems.hex_d2.hex_e3.Thm_Couret_InterIA_SingletonNecessity_mixedChunk66_valid
import Theorems.hex_22.hex_80.Thm_Couret_InterIA_SingletonNecessity_mixedChunk67_valid
import Theorems.hex_66.hex_7b.Thm_Couret_InterIA_SingletonNecessity_mixedChunk68_valid
import Theorems.hex_2f.hex_ba.Thm_Couret_InterIA_SingletonNecessity_mixedChunk69_valid
import Theorems.hex_64.hex_3b.Thm_Couret_InterIA_SingletonNecessity_mixedChunk6_valid
import Theorems.hex_9d.hex_16.Thm_Couret_InterIA_SingletonNecessity_mixedChunk70_valid
import Theorems.hex_a4.hex_1e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk71_valid
import Theorems.hex_b6.hex_2e.Thm_Couret_InterIA_SingletonNecessity_mixedChunk72_valid
import Theorems.hex_bd.hex_07.Thm_Couret_InterIA_SingletonNecessity_mixedChunk73_valid
import Theorems.hex_d5.hex_ff.Thm_Couret_InterIA_SingletonNecessity_mixedChunk74_valid
import Theorems.hex_e0.hex_10.Thm_Couret_InterIA_SingletonNecessity_mixedChunk75_valid
import Theorems.hex_84.hex_28.Thm_Couret_InterIA_SingletonNecessity_mixedChunk76_valid
import Theorems.hex_c2.hex_56.Thm_Couret_InterIA_SingletonNecessity_mixedChunk77_valid
import Theorems.hex_e0.hex_06.Thm_Couret_InterIA_SingletonNecessity_mixedChunk78_valid
import Theorems.hex_6e.hex_fe.Thm_Couret_InterIA_SingletonNecessity_mixedChunk7_valid
import Theorems.hex_b9.hex_a2.Thm_Couret_InterIA_SingletonNecessity_mixedChunk8_valid
import Theorems.hex_5a.hex_16.Thm_Couret_InterIA_SingletonNecessity_mixedChunk9_valid
import Definitions.hex_ef.hex_e1.Def_Couret_MatchingCertificateCore_fbb5abd3e874

set_option autoImplicit false

set_option maxRecDepth 1000000

set_option maxHeartbeats 20000000

namespace Couret.InterIA.SingletonNecessity























































































































































































































































































































































































theorem p2m_local_mixedData_valid : mixedData.all (valid true) = true := by

  simp only [mixedData, List.all_flatten, List.all_cons, List.all_nil, mixedChunk0_valid, mixedChunk1_valid, mixedChunk2_valid, mixedChunk3_valid, mixedChunk4_valid, mixedChunk5_valid, mixedChunk6_valid, mixedChunk7_valid, mixedChunk8_valid, mixedChunk9_valid, mixedChunk10_valid, mixedChunk11_valid, mixedChunk12_valid, mixedChunk13_valid, mixedChunk14_valid, mixedChunk15_valid, mixedChunk16_valid, mixedChunk17_valid, mixedChunk18_valid, mixedChunk19_valid, mixedChunk20_valid, mixedChunk21_valid, mixedChunk22_valid, mixedChunk23_valid, mixedChunk24_valid, mixedChunk25_valid, mixedChunk26_valid, mixedChunk27_valid, mixedChunk28_valid, mixedChunk29_valid, mixedChunk30_valid, mixedChunk31_valid, mixedChunk32_valid, mixedChunk33_valid, mixedChunk34_valid, mixedChunk35_valid, mixedChunk36_valid, mixedChunk37_valid, mixedChunk38_valid, mixedChunk39_valid, mixedChunk40_valid, mixedChunk41_valid, mixedChunk42_valid, mixedChunk43_valid, mixedChunk44_valid, mixedChunk45_valid, mixedChunk46_valid, mixedChunk47_valid, mixedChunk48_valid, mixedChunk49_valid, mixedChunk50_valid, mixedChunk51_valid, mixedChunk52_valid, mixedChunk53_valid, mixedChunk54_valid, mixedChunk55_valid, mixedChunk56_valid, mixedChunk57_valid, mixedChunk58_valid, mixedChunk59_valid, mixedChunk60_valid, mixedChunk61_valid, mixedChunk62_valid, mixedChunk63_valid, mixedChunk64_valid, mixedChunk65_valid, mixedChunk66_valid, mixedChunk67_valid, mixedChunk68_valid, mixedChunk69_valid, mixedChunk70_valid, mixedChunk71_valid, mixedChunk72_valid, mixedChunk73_valid, mixedChunk74_valid, mixedChunk75_valid, mixedChunk76_valid, mixedChunk77_valid, mixedChunk78_valid, Bool.and_self]

end Couret.InterIA.SingletonNecessity
































































































theorem solution : @Eq.{1} Bool
  (@List.all.{0} Couret.InterIA.SingletonNecessity.Certificate Couret.InterIA.SingletonNecessity.mixedData
    (Couret.InterIA.SingletonNecessity.valid Bool.true))
  Bool.true := @_root_.Couret.InterIA.SingletonNecessity.p2m_local_mixedData_valid

