-- Prove2me | Theorems.hex_f4.hex_2e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_goodCount_mem
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.goodCount_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:41.630658+00:00
-- url     : https://prove2.me/theorems/f42ee71d-c014-56b8-9282-e16594176bd4
-- title:
--   Symmetric Form Blocks: good Count mem
-- statement:
--   The Symmetric Form Blocks construction uses the good Count mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodCountMem.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodCountMem.lean#L11-L22

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks
import Definitions.hex_40.hex_9b.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_FinalLL
import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M Formalism.GM.ProjS

theorem Formalism.MainNotions.G.SymmetricFormBlocks.goodCount_mem (p : ℕ) [Fact p.Prime] {Vs : Type} [AddCommGroup Vs] [Module ℤ_[p] Vs]
    (be : Vs → Vs → ℚ_[p]) (L : Submodule ℤ_[p] Vs) (D : ℤ) :
    ∃ x y : Fin (goodCount p be L D) → Vs, (∀ i, x i ∈ L) ∧ (∀ i, y i ∈ L) ∧
      ∀ i j, be (x i) (y j) = if i = j then (p : ℚ_[p]) ^ D else 0 := by sorry
