-- Prove2me | Theorems.hex_f0.hex_bf.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_bound
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:16:39.208654+00:00
-- url     : https://prove2.me/theorems/f0bf46fc-abf0-4742-9785-4d8ab62aea9f
-- title:
--   Col Asm: len bound
-- statement:
--   The Col Asm construction uses the len bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L78-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean#L78-L119

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ColAsm.len_bound (a : O) (g e : ℕ) (Z Bc I : Submodule O M) (s : Finset M)
    (hcard : s.card ≤ g) (hZ : Submodule.span O (s : Set M) ⊔ Bc = Z) (hBc : Bc ≤ I)
    (hI : ∀ p ∈ Z, a ^ e • p ∈ I) :
    Module.length O (↥Z ⧸ I.comap Z.subtype) ≤
      (g : ℕ∞) * (e : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
