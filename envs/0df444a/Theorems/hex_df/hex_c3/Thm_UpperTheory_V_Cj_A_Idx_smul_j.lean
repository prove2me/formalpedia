-- Prove2me | Theorems.hex_df.hex_c3.Thm_UpperTheory_V_Cj_A_Idx_smul_j
-- name    : UpperTheory.V.Cj.A.Idx.smul_j
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:47:04.305017+00:00
-- url     : https://prove2.me/theorems/dfc3523f-d080-50ba-bd79-c99e665d8cd0
-- title:
--   Idx: smul j
-- statement:
--   The Idx construction uses the smul j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/SplitFacts.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/SplitFacts.lean#L28-L28

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.A

theorem UpperTheory.V.Cj.A.Idx.smul_j {Γ J : Type} [Group Γ] (γ : Γ) (i : Idx Γ J) : (γ • i).j = i.j := by sorry

attribute [defeq] UpperTheory.V.Cj.A.Idx.smul_j
