-- Prove2me | Theorems.hex_ec.hex_5d.Thm_GlobalTheory_Mem_SStageInhab_exists_locAt_split_iff
-- name    : GlobalTheory.Mem.SStageInhab.exists_locAt_split_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:52.652481+00:00
-- url     : https://prove2.me/theorems/ec5d3d3d-fbc4-56c3-b94f-aa7a8f53c92b
-- title:
--   SStage Inhab: exists loc At split iff
-- statement:
--   The SStage Inhab construction uses the exists loc At split iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInnerProductSpace.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInnerProductSpace.lean#L44-L54

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerProductSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SStageInhab
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem

theorem GlobalTheory.Mem.SStageInhab.exists_locAt_split_iff (B : Base) (h2 : Module.finrank B.host.F B.host.E = 2) (hne : B.toPre.conjF ≠ AlgHom.id _ _) (p) :
    ∃ L : Formalism.MainNotions.S.Loc.LocAt B.host.F B.host.E B.toPre.conjF p, (L.split.isSome ↔
    Formalism.MainNotions.S.Loc.resChar p ∈ ({B.host.g 0, B.host.g 1} : Finset ℕ)) := by sorry
