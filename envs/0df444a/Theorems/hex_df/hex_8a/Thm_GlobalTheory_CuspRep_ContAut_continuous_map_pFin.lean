-- Prove2me | Theorems.hex_df.hex_8a.Thm_GlobalTheory_CuspRep_ContAut_continuous_map_pFin
-- name    : GlobalTheory.CuspRep.ContAut.continuous_map_pFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:59.510359+00:00
-- url     : https://prove2.me/theorems/df8a8206-a562-5543-9d3d-c227a1e6284f
-- title:
--   Cont Aut: continuous map p Fin
-- statement:
--   The Cont Aut construction uses the continuous map p Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L21-L23

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ContAut
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
omit [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.ContAut.continuous_map_pFin :
    Continuous (GeneralLinearGroup.map (pFin E) : GA E a → GL (Fin a) (Af E)) := by sorry
