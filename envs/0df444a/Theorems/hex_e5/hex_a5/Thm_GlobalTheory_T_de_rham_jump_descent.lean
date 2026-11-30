-- Prove2me | Theorems.hex_e5.hex_a5.Thm_GlobalTheory_T_de_rham_jump_descent
-- name    : GlobalTheory.T.de_rham_jump_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:47.399856+00:00
-- url     : https://prove2.me/theorems/e5a5985b-d862-4705-ad94-e0e3c345e4e5
-- title:
--   T: de rham jump descent
-- statement:
--   The T construction uses the de rham jump descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.de_rham_jump_descent : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' LL : FinExt l) (h : K.1 ≤ K'.1) (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (u : ℤ), (DdR (P.PD K') (Y.ρ.comp (Subgroup.inclusion (GK_le h))) ⊓ FilV (P.PD K') (LL := ↥LL.1) (V := Y.V) (u + 1) ≠ DdR (P.PD K') (Y.ρ.comp (Subgroup.inclusion (GK_le h))) ⊓ FilV (P.PD K') (LL := ↥LL.1) (V := Y.V) u) ↔ (DdR (P.PD K) Y.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := Y.V) (u + 1) ≠ DdR (P.PD K) Y.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := Y.V) u) := by sorry
