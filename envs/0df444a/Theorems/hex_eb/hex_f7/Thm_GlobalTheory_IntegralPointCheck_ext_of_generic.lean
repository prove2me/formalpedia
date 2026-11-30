-- Prove2me | Theorems.hex_eb.hex_f7.Thm_GlobalTheory_IntegralPointCheck_ext_of_generic
-- name    : GlobalTheory.IntegralPointCheck.ext_of_generic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:19.125487+00:00
-- url     : https://prove2.me/theorems/ebf7b97d-483b-5c97-afe4-6294b62c75e0
-- title:
--   Integral Point Check: ext of generic
-- statement:
--   The Integral Point Check construction uses the ext of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/IsFractionRingIntO.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/IsFractionRingIntO.lean#L42-L63

import Mathlib
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_IsFractionRingIntO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.MainNotions.DIV.Cons (SCF intO)
open Formalism.L2.Pj.PointsOfFlagModel
open GlobalTheory GlobalTheory.IntegralPointCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {p : ℕ} {Y : Model Xo c β} {C : SCF p}

theorem GlobalTheory.IntegralPointCheck.ext_of_generic (P P' : PtC Y C) (h : P.y = P'.y) : P = P' := by sorry
