-- Prove2me | Theorems.hex_e0.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isGrpPullback_tw
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.isGrpPullback_tw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:07.738838+00:00
-- url     : https://prove2.me/theorems/e0d3629f-c6dd-4cf7-8eda-80190eee6766
-- title:
--   Hodge Conj: is Grp Pullback tw
-- statement:
--   The Hodge Conj construction uses the is Grp Pullback tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L88-L98

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.isGrpPullback_tw {X : Scheme.{0}} {G : Over X} [GrpObj G] {A : Over (Sp ℂ)} [GrpObj A]
    {z : Sp ℂ ⟶ X} {φ : A.left ⟶ G.left} (h : IsGrpPullback A G z φ) :
    IsGrpPullback (tw A) G (cc ≫ z) φ := by sorry
