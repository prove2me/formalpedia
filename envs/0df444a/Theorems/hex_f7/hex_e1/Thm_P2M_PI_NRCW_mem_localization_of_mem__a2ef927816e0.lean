-- Prove2me | Theorems.hex_f7.hex_e1.Thm_P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
-- name    : P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:33:13.616143+00:00
-- url     : https://prove2.me/theorems/f7e142d6-c745-461d-8606-bc4c5ada5f25
-- title:
--   P2 M PI NRCW mem localization of mem  a2ef927816e0: P2 M PI NRCW mem localization of mem  a2ef927816e0
-- statement:
--   The P2 M PI NRCW mem localization of mem  a2ef927816e0 construction uses the P2 M PI NRCW mem localization of mem  a2ef927816e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/CoefXOfMemSpanO.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/CoefXOfMemSpanO.lean#L87-L88

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (P : HeightOneSpectrum (𝓞 D.host.E))

theorem P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0 {L : Submodule (𝓞 D.host.E) (VS D).V} {x : (VS D).V} (hx : x ∈ L) : x ∈ LP P L := by sorry

alias «PI».«NRCW».«mem_localization_of_mem₃» := P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
