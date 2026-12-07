-- Prove2me | Theorems.hex_fd.hex_dc.Thm_UpperTheory_V_HV_thmHV_of_counts
-- name    : UpperTheory.V.HV.thmHV_of_counts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:42.788287+00:00
-- url     : https://prove2.me/theorems/fddc7992-2f9d-5fe7-bc0f-610deb40121d
-- title:
--   HV: thm HV of counts
-- statement:
--   The HV construction uses the thm HV of counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/JointWinOfCounts.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/JointWinOfCounts.lean#L20-L23

import Definitions.hex_36.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountI
import Definitions.hex_6e.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PZeroLe
import Definitions.hex_de.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountZ
import Definitions.hex_52.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountVs
import Definitions.hex_e8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountIV
import Definitions.hex_3d.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_FinalLe
import Definitions.hex_2c.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SumOut
import Definitions.hex_f9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PointArith
import Definitions.hex_78.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ThmHV
import Definitions.hex_f4.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AdmissibleOfPageN
import Definitions.hex_b0.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_JointWinOfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.GaloisCohomology UpperTheory.Top
open UpperTheory UpperTheory.V UpperTheory.V.HV

theorem UpperTheory.V.HV.thmHV_of_counts (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK) {CK : ℝ}
    (hK : LemmaK CK) (h1 : CountI) (h2 : CountII) (h3 : CountIII) (h5 : CountV) (hZ : CountZ) (K : BConst) {Ct : ℝ}
    (hC : 0 < Ct) : ThmHV K Ct := by sorry
