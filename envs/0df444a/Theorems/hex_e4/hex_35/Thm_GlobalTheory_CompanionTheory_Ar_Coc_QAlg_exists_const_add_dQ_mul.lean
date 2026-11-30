-- Prove2me | Theorems.hex_e4.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Coc_QAlg_exists_const_add_dQ_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.QAlg.exists_const_add_dQ_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:14:07.357407+00:00
-- url     : https://prove2.me/theorems/e435eb8d-a0ce-5146-b14f-cd06427c9552
-- title:
--   QAlg: exists const add d Q mul
-- statement:
--   The QAlg construction uses the exists const add d Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetAugmentationOnePthPower.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetAugmentationOnePthPower.lean#L10-L23

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_59.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetAugmentationOnePthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.QAlg

theorem GlobalTheory.CompanionTheory.Ar.Coc.QAlg.exists_const_add_dQ_mul (B : Type) [CommRing B] (m : ℕ) (x : Jet B Unit m) :
    ∃ (b : B) (y : Jet B Unit m), x = algebraMap B _ b + dQ B m * y := by sorry
