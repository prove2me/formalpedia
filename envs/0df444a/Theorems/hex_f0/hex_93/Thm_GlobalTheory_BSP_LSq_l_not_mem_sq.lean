-- Prove2me | Theorems.hex_f0.hex_93.Thm_GlobalTheory_BSP_LSq_l_not_mem_sq
-- name    : GlobalTheory.BSP.LSq.l_not_mem_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:27:00.826069+00:00
-- url     : https://prove2.me/theorems/f093256e-f36e-5b23-b7f0-604c9b349cd1
-- title:
--   LSq: l not mem sq
-- statement:
--   The LSq construction uses the l not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L72-L81

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LSq

theorem GlobalTheory.BSP.LSq.l_not_mem_sq : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (m : Ideal A),
    m ≠ ⊤ → (l : A) ∈ m → (l : A) ∉ m ^ 2 ∧ D.δ (l : A) ∉ m := by sorry
