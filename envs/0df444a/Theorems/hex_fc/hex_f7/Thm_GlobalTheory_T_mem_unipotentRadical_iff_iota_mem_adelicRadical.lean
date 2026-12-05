-- Prove2me | Theorems.hex_fc.hex_f7.Thm_GlobalTheory_T_mem_unipotentRadical_iff_iota_mem_adelicRadical
-- name    : GlobalTheory.T.mem_unipotentRadical_iff_iota_mem_adelicRadical
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:22.224485+00:00
-- url     : https://prove2.me/theorems/fcf74b54-bd30-55d1-8150-815f96facd5e
-- title:
--   T: mem unipotent Radical iff iota mem adelic Radical
-- statement:
--   The T construction uses the mem unipotent Radical iff iota mem adelic Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemUnipotentRadicalIffIotaMemAdelicRadicalStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemUnipotentRadicalIffIotaMemAdelicRadicalStatement.lean#L11-L12

import Mathlib
import Definitions.hex_8d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemUnipotentRadicalIffIotaMemAdelicRadical
import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_92.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_AdBridge
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_a4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemUnipotentRadicalIffIotaMemAdelicRadicalStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta MeasureTheory NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_unipotentRadical_iff_iota_mem_adelicRadical : ∀ (D : D7) {r : ℕ} (C : Matrix (Fin (D.sp.Y 0).rank) (Fin r) D.host.E), IsIsoFrame (D.sp.Y 0) C → ∀ g : GA D (D.sp.Y 0), g ∈ NI (D.sp.Y 0) C ↔ Formalism.IndefR.RationalEmbedding.iota D g ∈ (Formalism.IndefR.RationalEmbedding.inst D).NA (Submodule.span (Formalism.IndefR.RationalEmbedding.inst D).E (Set.range C.col)) := by sorry
