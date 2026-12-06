-- Prove2me | Theorems.hex_f6.hex_9d.Thm_GlobalTheory_T_equivariantDoubleCosetSection_mem_equivariant
-- name    : GlobalTheory.T.equivariantDoubleCosetSection_mem_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:08:54.786941+00:00
-- url     : https://prove2.me/theorems/f69d69fe-b366-58a2-ba10-1388d708aa99
-- title:
--   T: equivariant Double Coset Section mem equivariant
-- statement:
--   The T construction uses the equivariant Double Coset Section mem equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantDoubleCosetSectionMemEquivariantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantDoubleCosetSectionMemEquivariantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariant
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_1a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariantStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.equivariantDoubleCosetSection_mem_equivariant : ∀ (G H V : Type) [Group G] [Group H] [AddCommGroup V] [Module ℂ V] (ι : H →* G) (ρ : Representation ℂ H V) (K' : Subgroup G) (x : G) (v : V), secM ι ρ K' x v ∈ eqvM ι ρ K' := by sorry
