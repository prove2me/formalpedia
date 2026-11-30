-- Prove2me | Theorems.hex_ed.hex_73.Thm_UpperTheory_V_AlgebraTools_qRegAt_uLim
-- name    : UpperTheory.V.AlgebraTools.qRegAt_uLim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:05.102617+00:00
-- url     : https://prove2.me/theorems/ed73ad34-832d-5a0a-b13f-46470c0debd1
-- title:
--   Algebra Tools: q Reg At u Lim
-- statement:
--   The Algebra Tools construction uses the q Reg At u Lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegLim.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegLim.lean#L8-L37

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimKer
import Definitions.hex_4f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.qRegAt_uLim :
    ∀ (R σ : Type) [CommRing R] [Finite σ] (F : Filter ℕ), F ≤ atTop → ∀ (I : ℕ → Ideal R) (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (y : σ → R) (a k : ℕ), Antitone I → a < k →
      (∀ j, ∀ᶠ N in F, QRegAt (M N) y (I j) a) →
      QRegAt (ULim F (fun j => Ideal.span (Set.range y) ^ k ⊔ I j) M) y ⊥ a := by sorry
