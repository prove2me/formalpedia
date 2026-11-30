-- Prove2me | Theorems.hex_e9.hex_e4.Thm_DualFramesAlt_eigenRingInvariants_bin_mod
-- name    : DualFramesAlt.eigenRingInvariants.bin_mod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:34.876362+00:00
-- url     : https://prove2.me/theorems/e9e400ba-b8d9-4771-96b8-848d14448ced
-- title:
--   eigen Ring Invariants: bin mod
-- statement:
--   The eigen Ring Invariants construction uses the bin mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L182-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L182-L199

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]

theorem DualFramesAlt.eigenRingInvariants.bin_mod (ω : ℤ_[l]) : ∃ k : PowerSeries ℤ_[l],
    binomialSeries ℤ_[l] ω = (1 + X) ^ (PadicInt.toZMod ω).val + brk l (l : ℤ_[l]) * k := by sorry
