-- Prove2me | Theorems.hex_dc.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockRootsCuspidal_IsBlockRoots_le_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal.IsBlockRoots.le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:01:15.701476+00:00
-- url     : https://prove2.me/theorems/dc083693-b4d5-4a4a-89d3-cab92f2bbae6
-- title:
--   Is Block Roots: le one
-- statement:
--   The Is Block Roots construction uses the le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/BlockRootsCuspidal.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/BlockRootsCuspidal.lean#L44-L58

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal.IsBlockRoots.le_one {F : Type} [Monoid F] {g : ℕ} {B : Multiset (ℕ × ℕ)} {Rt : Multiset F}
    (h : IsBlockRoots g B Rt) (hR : Rt.Nodup) : ∀ p ∈ B, 0 < p.1 → p.2 ≤ 1 := by sorry
