-- Prove2me | Theorems.hex_f9.hex_7b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_exists_char
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.exists_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:23.44461+00:00
-- url     : https://prove2.me/theorems/f97befb6-f300-4cfb-91f0-5e43d0f34301
-- title:
--   Kernel Rank Algebraic: exists char
-- statement:
--   The Kernel Rank Algebraic construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L272-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L272-L284

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct

theorem PositivityTheory.Xgn.KernelRankAlgebraic.exists_char {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ χ : A →ₐ[k] k, RingHom.ker χ = m := by sorry
