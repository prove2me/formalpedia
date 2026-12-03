-- Prove2me | Theorems.hex_f9.hex_0a.Thm_GlobalTheory_MemLoc_PhiFix_acrisFrobeniusRingHom_algebraMap_envelope
-- name    : GlobalTheory.MemLoc.PhiFix.acrisFrobeniusRingHom_algebraMap_envelope
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:59:25.501883+00:00
-- url     : https://prove2.me/theorems/f90ac542-e4b8-5c3b-a62f-6a315ea43b54
-- title:
--   Phi Fix: acris Frobenius Ring Hom algebra Map envelope
-- statement:
--   The Phi Fix construction uses the acris Frobenius Ring Hom algebra Map envelope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFrobeniusFixedEqPadicInt.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisFrobeniusFixedEqPadicInt.lean#L200-L203

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.MemLoc.PhiFix.acrisFrobeniusRingHom_algebraMap_envelope (s : Per.Acris0 l) :
    phiA l (algebraMap (Per.Acris0 l) (Per.Acris l) s) = algebraMap (Per.Acris0 l) (Per.Acris l)
      ⟨Per.extP (Per.φA l) s, (GlobalTheory.CrisMaps.phiA_extends l).mem _ s.2⟩ := by sorry
