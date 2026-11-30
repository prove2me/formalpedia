-- Prove2me | Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_fderiv_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:18.542842+00:00
-- url     : https://prove2.me/theorems/dc256772-3360-4636-bdba-f1e435ecb34e
-- title:
--   Hodge Conj: fderiv conj
-- statement:
--   The Hodge Conj construction uses the fderiv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L163-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L163-L176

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
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.fderiv_conj (F : (Fin g → ℂ) → ℂ) (x w : Fin g → ℂ) :
    fderiv ℂ (fun z => starRingEnd ℂ (F (star z))) x w = starRingEnd ℂ (fderiv ℂ F (star x) (star w)) := by sorry
