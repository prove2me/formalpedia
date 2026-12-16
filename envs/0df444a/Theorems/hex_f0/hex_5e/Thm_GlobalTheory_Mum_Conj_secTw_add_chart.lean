-- Prove2me | Theorems.hex_f0.hex_5e.Thm_GlobalTheory_Mum_Conj_secTw_add_chart
-- name    : GlobalTheory.Mum.Conj.secTw_add_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:40:22.012689+00:00
-- url     : https://prove2.me/theorems/f05e1fbc-6d8d-5dec-80fd-0c019e3328a7
-- title:
--   Conj: sec Tw add chart
-- statement:
--   The Conj construction uses the sec Tw add chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaSectionsGaloisTwistChartAdd.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaSectionsGaloisTwistChartAdd.lean#L10-L17

import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_d4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaSectionsGaloisTwistChartAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj

theorem GlobalTheory.Mum.Conj.secTw_add_chart : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (N : ℕ)
    (σ : Kb R →ₐ[FractionRing R] Kb R) (t t' t'' : SecK A.L (snd (TFK (R := R) (Kb R)) A.A).left N),
    (∀ j, t''.f j = t.f j + t'.f j) → ∀ j, (secTw A N σ t'').f j = (secTw A N σ t).f j + (secTw A N σ t').f j := by sorry
