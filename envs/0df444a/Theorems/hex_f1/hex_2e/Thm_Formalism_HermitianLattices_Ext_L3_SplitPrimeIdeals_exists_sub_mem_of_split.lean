-- Prove2me | Theorems.hex_f1.hex_2e.Thm_Formalism_HermitianLattices_Ext_L3_SplitPrimeIdeals_exists_sub_mem_of_split
-- name    : Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals.exists_sub_mem_of_split
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:50:07.333145+00:00
-- url     : https://prove2.me/theorems/f12e75d7-d338-4024-b4d8-43eaa0a6f9fa
-- title:
--   Split Prime Ideals: exists sub mem of split
-- statement:
--   The Split Prime Ideals construction uses the exists sub mem of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/NotIsPrimeMapOfSplit.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/NotIsPrimeMapOfSplit.lean#L84-L97

import Mathlib
import Definitions.hex_a0.hex_9e.Def_Lemmata_GeneralBFactSecondVariant_Imports
import Definitions.hex_9a.hex_14.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NotIsPrimeMapOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals
variable {A B : Type*} [CommRing A] [CommRing B] {ι : A →+* B} {σ : B →+* B}

theorem Formalism.HermitianLattices.Ext.L3.SplitPrimeIdeals.exists_sub_mem_of_split (hσ : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    {P : Ideal B} (hP : P.IsMaximal) (hc : P.comap σ ≠ P) (b : B) : ∃ a : A, b - ι a ∈ P := by sorry
