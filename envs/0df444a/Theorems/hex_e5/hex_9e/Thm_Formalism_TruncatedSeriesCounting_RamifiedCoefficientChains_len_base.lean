-- Prove2me | Theorems.hex_e5.hex_9e.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_len_base
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.len_base
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:48:17.058825+00:00
-- url     : https://prove2.me/theorems/e59e48a2-608f-4434-ba98-8acb452bdea9
-- title:
--   Ramified Coefficient Chains: len base
-- statement:
--   The Ramified Coefficient Chains construction uses the len base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L89-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/SubSmulOneInjective.lean#L89-L111

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_61.hex_25.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_SubSmulOneInjective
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
open Module
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.len_base (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (ℓ : O) :
    Module.length O (R ⧸ LinearMap.range ((0 : Module.End O R) - ℓ • (1 : Module.End O R))) =
      (Module.finrank O R : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by sorry
