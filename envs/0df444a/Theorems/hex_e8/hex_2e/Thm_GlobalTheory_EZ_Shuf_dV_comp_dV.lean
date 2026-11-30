-- Prove2me | Theorems.hex_e8.hex_2e.Thm_GlobalTheory_EZ_Shuf_dV_comp_dV
-- name    : GlobalTheory.EZ.Shuf.dV_comp_dV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:59.291032+00:00
-- url     : https://prove2.me/theorems/e82e814f-21d0-562f-9023-c22272bb69c7
-- title:
--   Shuf: d V comp d V
-- statement:
--   The Shuf construction uses the d V comp d V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBisimplicialShuffleOperators.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBisimplicialShuffleOperators.lean#L90-L101

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_37.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Shuf

theorem GlobalTheory.EZ.Shuf.dV_comp_dV (a b x y c d : ℕ) : dV a b x y ≫ dV x y c d = 0 := by sorry
