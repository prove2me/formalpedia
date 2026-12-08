-- Prove2me | Theorems.hex_dc.hex_94.Thm_GlobalTheory_CompactOpenIntegers_cut_mem
-- name    : GlobalTheory.CompactOpenIntegers.cut_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:21:46.13548+00:00
-- url     : https://prove2.me/theorems/dc943464-b787-5555-8547-9d381c281268
-- title:
--   Compact Open Integers: cut mem
-- statement:
--   The Compact Open Integers construction uses the cut mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L504-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L504-L519

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_09.hex_ed.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_cut_mem
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_c2.hex_b7.Thm_Formalism_FourierDecayAlt_P_GermSumLattices_cut_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompactOpenIntegers.cut_mem {σ : S →+* S} {J : Matrix n n S} {e : S} (he : e * e = e) (hσ : σ e = e) {g : GL n S}
    (hg : g ∈ Formalism.UG.UJ σ J) : Units.map (cutHom he) g ∈ Formalism.UG.UJ σ J := by sorry
