-- Prove2me | Theorems.hex_fc.hex_7c.Thm_GlobalTheory_CuspRep_UnitTwist_normPowHom_val
-- name    : GlobalTheory.CuspRep.UnitTwist.normPowHom_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:07.320961+00:00
-- url     : https://prove2.me/theorems/fc7cf291-0deb-5019-a5de-abd5dce9dc6c
-- title:
--   Unit Twist: norm Pow Hom val
-- statement:
--   The Unit Twist construction uses the norm Pow Hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L23-L23

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.UnitTwist

theorem GlobalTheory.CuspRep.UnitTwist.normPowHom_val (t : ℝ) (z : ℂˣ) : ((normPowHom t z : ℂˣ) : ℂ) = ((‖(z : ℂ)‖ ^ t : ℝ) : ℂ) := by sorry
