-- Prove2me | Theorems.hex_e8.hex_6e.Thm_GlobalTheory_CuspRep_UnitTwist_isCompact_isUnitAt
-- name    : GlobalTheory.CuspRep.UnitTwist.isCompact_isUnitAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:02.015263+00:00
-- url     : https://prove2.me/theorems/e86e6e2c-9d65-5832-977c-a8f27da5d176
-- title:
--   Unit Twist: is Compact is Unit At
-- statement:
--   The Unit Twist construction uses the is Compact is Unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRepUnitaryTwistExists.lean#L41-L59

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
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CuspRep.UnitTwist.isCompact_isUnitAt (w : HeightOneSpectrum (𝓞 E)) :
    IsCompact {x : (w.adicCompletion E)ˣ | IsUnitAt w x} := by sorry
