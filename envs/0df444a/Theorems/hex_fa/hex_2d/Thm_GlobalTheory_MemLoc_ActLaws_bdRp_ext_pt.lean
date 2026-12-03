-- Prove2me | Theorems.hex_fa.hex_2d.Thm_GlobalTheory_MemLoc_ActLaws_bdRp_ext_pt
-- name    : GlobalTheory.MemLoc.ActLaws.bdRp_ext_pt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:32:02.256541+00:00
-- url     : https://prove2.me/theorems/fa2d1df3-1476-53f5-8708-3f9dc2784a34
-- title:
--   Act Laws: bd Rp ext pt
-- statement:
--   The Act Laws construction uses the bd Rp ext pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L124-L134

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.ActLaws.bdRp_ext_pt (f : Per.AinfP l →+* Per.AinfP l) (hf : Per.kerP l ≤ (Per.kerP l).comap f)
    (φ ψ : Per.BdRp l →+* Per.BdRp l)
    (hφ : ∀ r, φ (algebraMap (Per.AinfP l) (Per.BdRp l) r) = algebraMap (Per.AinfP l) (Per.BdRp l) (f r))
    (hψ : ∀ r, ψ (algebraMap (Per.AinfP l) (Per.BdRp l) r) = algebraMap (Per.AinfP l) (Per.BdRp l) (f r))
    (x : Per.BdRp l) : φ x = ψ x := by sorry
