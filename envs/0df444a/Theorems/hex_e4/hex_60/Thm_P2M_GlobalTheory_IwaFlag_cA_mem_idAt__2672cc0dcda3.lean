-- Prove2me | Theorems.hex_e4.hex_60.Thm_P2M_GlobalTheory_IwaFlag_cA_mem_idAt__2672cc0dcda3
-- name    : P2M_GlobalTheory_IwaFlag_cA_mem_idAt__2672cc0dcda3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:35:33.403172+00:00
-- url     : https://prove2.me/theorems/e460b973-bb0d-5934-b409-fb7aa43b67dc
-- title:
--   P2 M Global Theory Iwa Flag c A mem id At  2672cc0dcda3: P2 M Global Theory Iwa Flag c A mem id At  2672cc0dcda3
-- statement:
--   The P2 M Global Theory Iwa Flag c A mem id At  2672cc0dcda3 construction uses the P2 M Global Theory Iwa Flag c A mem id At  2672cc0dcda3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagStabilizerEqUnipotentTorusLeviAtPlace.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagStabilizerEqUnipotentTorusLeviAtPlace.lean#L17-L21

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_c0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagStabilizerEqUnipotentTorusLeviAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaFlag
variable {D : D7}

theorem P2M_GlobalTheory_IwaFlag_cA_mem_idAt__2672cc0dcda3 {v : Pl D} {y : AE D} (h : y ∈ idAt D (· = v)) : cA D y ∈ idAt D (· = v) := by sorry

alias «GlobalTheory».«IwaFlag».«cA_mem_idAt'» := P2M_GlobalTheory_IwaFlag_cA_mem_idAt__2672cc0dcda3
