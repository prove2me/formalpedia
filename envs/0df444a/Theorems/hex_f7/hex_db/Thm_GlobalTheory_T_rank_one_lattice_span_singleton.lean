-- Prove2me | Theorems.hex_f7.hex_db.Thm_GlobalTheory_T_rank_one_lattice_span_singleton
-- name    : GlobalTheory.T.rank_one_lattice_span_singleton
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:42.218797+00:00
-- url     : https://prove2.me/theorems/f7db5fbc-45be-4a7a-a8b9-04844d2b30ef
-- title:
--   T: rank one lattice span singleton
-- statement:
--   The T construction uses the rank one lattice span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneLatticeSpanSingletonStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneLatticeSpanSingletonStatement.lean#L7-L8

import Mathlib
import Definitions.hex_52.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingleton
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingletonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_one_lattice_span_singleton : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (I : Type) [Finite I] (u : I → V), v.Integers O → Module.finrank C V = 1 → (∃ i, u i ≠ 0) → ∃ w : V, w ≠ 0 ∧ Submodule.span O (Set.range u) = Submodule.span O {w} := by sorry
