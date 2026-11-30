-- Prove2me | Theorems.hex_dd.hex_70.Thm_GlobalTheory_SphCyclic_eqBlocks_mod
-- name    : GlobalTheory.SphCyclic.eqBlocks_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:09.66253+00:00
-- url     : https://prove2.me/theorems/dd7031ab-0ecb-5b8a-a46c-27c48242833a
-- title:
--   Sph Cyclic: eq Blocks mod
-- statement:
--   The Sph Cyclic construction uses the eq Blocks mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRepEqBlocks.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRepEqBlocks.lean#L20-L21

import Mathlib
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRepEqBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL Matrix ValuativeRel

theorem GlobalTheory.SphCyclic.eqBlocks_mod {j t : ℕ} (a : Fin j) (s : Fin t) : (eqBlocks j t ⟨a, s⟩ : ℕ) % t = s := by sorry
