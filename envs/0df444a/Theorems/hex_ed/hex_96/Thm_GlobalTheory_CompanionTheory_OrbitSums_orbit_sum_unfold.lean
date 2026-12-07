-- Prove2me | Theorems.hex_ed.hex_96.Thm_GlobalTheory_CompanionTheory_OrbitSums_orbit_sum_unfold
-- name    : GlobalTheory.CompanionTheory.OrbitSums.orbit_sum_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:34.967625+00:00
-- url     : https://prove2.me/theorems/ed9624da-5edd-5c9e-8a83-d0821dfe4cc7
-- title:
--   Orbit Sums: orbit sum unfold
-- statement:
--   The Orbit Sums construction uses the orbit sum unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumOverCosetRepresentatives.lean#L41-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumOverCosetRepresentatives.lean#L41-L85

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_b7.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumOverCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitSums

theorem GlobalTheory.CompanionTheory.OrbitSums.orbit_sum_unfold {H A : Type} [CommGroup H] [AddCommGroup A] (T : AddSubgroup A)
    (φ : H → A) (hT : ∀ h, φ h ∈ T) (hφ : ∀ a b, φ (a * b) = φ a + φ b) (R : Finset A)
    (hR : ∀ r ∈ R, r ∈ T) (hu : ∀ m ∈ T, ∃! r, r ∈ R ∧ ∃ h, m = r + φ h)
    (hK : Finite {h : H // φ h = 0}) (F : A → ℂ) (s : ℂ)
    (hs : HasSum (fun m : T => F m) s) :
    HasSum (fun h : H => ∑ r ∈ R, F (r + φ h)) ((Nat.card {h : H // φ h = 0} : ℂ) * s) := by sorry
