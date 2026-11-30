-- Prove2me | Theorems.hex_e2.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_hodgeInnerProduct_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.hodgeInnerProduct_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:09.559548+00:00
-- url     : https://prove2.me/theorems/e21a4733-404d-4ca0-9b7f-611b5a20c8c2
-- title:
--   Hodge Conj: hodge Inner Product conj
-- statement:
--   The Hodge Conj construction uses the hodge Inner Product conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L337-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L337-L352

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.hodgeInnerProduct_conj {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} {z : Sp ℂ ⟶ X}
    {v w : epsAt z ⟶ G} {v' w' : epsAt (cc ≫ z) ⟶ G} {c : ℂ}
    (hv : v'.left = spMap (dualMap (starRingEnd ℂ)) ≫ v.left)
    (hw : w'.left = spMap (dualMap (starRingEnd ℂ)) ≫ w.left) (h : HodgeIP G L z v w c) :
    HodgeIP G L (cc ≫ z) v' w' (starRingEnd ℂ c) := by sorry
