-- Prove2me | Theorems.hex_fc.hex_4e.Thm_GlobalTheory_HCF_Decay_span_right
-- name    : GlobalTheory.HCF.Decay.span_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:23.395152+00:00
-- url     : https://prove2.me/theorems/fc4e9c46-57ff-5081-8cea-9c3a12b72d7c
-- title:
--   Decay: span right
-- statement:
--   The Decay construction uses the span right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L67-L69

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfAlternatingSumScaledUnipFDStatement
import Definitions.hex_43.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpanStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Decay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {L : Subgroup (GL (Fin a) (Af E))}
  {W : Submodule ℂ (Kinf E a → ℂ)} {X : Set (Module.End ℂ (Sm E a) → ℂ)} {N : ℕ}

theorem GlobalTheory.HCF.Decay.span_right {φ : Sm E a} (hφ : φ ∈ Submodule.span ℂ (formsGL E a L W X N)) {l : GL (Fin a) (Af E)} (hl : l ∈ L)
    (g : GA E a) : φ.1 (g * finGL E a l) = φ.1 g := by sorry
