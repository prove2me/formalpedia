-- Prove2me | Theorems.hex_e6.hex_72.Thm_GlobalTheory_SplitOfSquare_exists_valuation_lt_one
-- name    : GlobalTheory.SplitOfSquare.exists_valuation_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:31:41.741735+00:00
-- url     : https://prove2.me/theorems/e6722395-85b7-5807-b555-0982a06900a0
-- title:
--   Split Of Square: exists valuation lt one
-- statement:
--   The Split Of Square construction uses the exists valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L14-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L14-L66

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.SplitOfSquare

theorem GlobalTheory.SplitOfSquare.exists_valuation_lt_one {F : Type} [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 F)) (a : F) (ha : a ≠ 0)
    (h : IsSquare (algebraMap F (u.adicCompletion F) a)) : ∃ c : F, u.valuation F (1 / 4 - c ^ 2 * a) < 1 := by sorry
