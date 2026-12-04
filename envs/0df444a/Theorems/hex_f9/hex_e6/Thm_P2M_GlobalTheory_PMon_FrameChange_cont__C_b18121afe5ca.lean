-- Prove2me | Theorems.hex_f9.hex_e6.Thm_P2M_GlobalTheory_PMon_FrameChange_cont__C_b18121afe5ca
-- name    : P2M_GlobalTheory_PMon_FrameChange_cont__C_b18121afe5ca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:55:11.657533+00:00
-- url     : https://prove2.me/theorems/f9e68b78-b4eb-5606-bbf4-f9a840d48d02
-- title:
--   P2 M Global Theory PMon Frame Change cont  C b18121afe5ca: P2 M Global Theory PMon Frame Change cont  C b18121afe5ca
-- statement:
--   The P2 M Global Theory PMon Frame Change cont  C b18121afe5ca construction uses the P2 M Global Theory PMon Frame Change cont  C b18121afe5ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepOfFrobeniusFixedFrameChange.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepOfFrobeniusFixedFrameChange.lean#L30-L43

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameChange
open Topology Filter

theorem P2M_GlobalTheory_PMon_FrameChange_cont__C_b18121afe5ca {l : ℕ} [Fact l.Prime] (y : ℂ_[l]) : Continuous fun g : GQ l => Formalism.Per.σC g y := by sorry

alias «GlobalTheory».«PMon».«FrameChange».«cont_σC» := P2M_GlobalTheory_PMon_FrameChange_cont__C_b18121afe5ca
