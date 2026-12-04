-- Prove2me | Theorems.hex_fa.hex_5a.Thm_GlobalTheory_CompanionTheory_IdemObj_aic_quot
-- name    : GlobalTheory.CompanionTheory.IdemObj.aic_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:08:07.279622+00:00
-- url     : https://prove2.me/theorems/fa5aca1b-5add-5813-b40d-0b007116c363
-- title:
--   Idem Obj: aic quot
-- statement:
--   The Idem Obj construction uses the aic quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L100-L115

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {R : Type} [CommRing R] {e : R}

theorem GlobalTheory.CompanionTheory.IdemObj.aic_quot (h : ∀ P : Polynomial R, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x)
    (P : Polynomial (Q e)) (hm : P.Monic) (hd : 0 < P.natDegree) : ∃ x, P.IsRoot x := by sorry
