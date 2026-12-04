-- Prove2me | Theorems.hex_f1.hex_d3.Thm_P2M_GlobalTheory_Mem_Col2_AmbIn___ne_zero_aca45dc95e40
-- name    : P2M_GlobalTheory_Mem_Col2_AmbIn___ne_zero_aca45dc95e40
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:41.411157+00:00
-- url     : https://prove2.me/theorems/f1d3447b-e5f4-5636-9dbd-974f3961d10c
-- title:
--   P2 M Global Theory Mem Col2 Amb In   ne zero aca45dc95e40: P2 M Global Theory Mem Col2 Amb In   ne zero aca45dc95e40
-- statement:
--   The P2 M Global Theory Mem Col2 Amb In   ne zero aca45dc95e40 construction uses the P2 M Global Theory Mem Col2 Amb In   ne zero aca45dc95e40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L149-L158

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct

theorem P2M_GlobalTheory_Mem_Col2_AmbIn___ne_zero_aca45dc95e40 {R : Ranks} {H : Host R} (J : AmbIn H) : J.δ ≠ 0 := by sorry

alias «GlobalTheory».«Mem».«Col2».«AmbIn».«δ_ne_zero» := P2M_GlobalTheory_Mem_Col2_AmbIn___ne_zero_aca45dc95e40
