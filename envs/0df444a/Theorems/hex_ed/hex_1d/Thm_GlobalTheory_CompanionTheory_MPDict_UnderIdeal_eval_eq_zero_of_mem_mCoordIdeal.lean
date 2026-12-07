-- Prove2me | Theorems.hex_ed.hex_1d.Thm_GlobalTheory_CompanionTheory_MPDict_UnderIdeal_eval_eq_zero_of_mem_mCoordIdeal
-- name    : GlobalTheory.CompanionTheory.MPDict.UnderIdeal.eval_eq_zero_of_mem_mCoordIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:01.803395+00:00
-- url     : https://prove2.me/theorems/ed1d4e93-2d29-5af8-948b-2acb5d228990
-- title:
--   Under Ideal: eval eq zero of mem m Coord Ideal
-- statement:
--   The Under Ideal construction uses the eval eq zero of mem m Coord Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexPointLiftsToMulticone.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexPointLiftsToMulticone.lean#L24-L46

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_bc.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointHasNonzeroLift
import Definitions.hex_a4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImageZMCoordIdealOfEq
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.UnderIdeal
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {A Ω : Type*} [CommRing A] [Field Ω]

theorem GlobalTheory.CompanionTheory.MPDict.UnderIdeal.eval_eq_zero_of_mem_mCoordIdeal (e : A →+* Ω) (he : Function.Injective e) (ρ : (Σ k, ι k) → A)
    {f : Geo.MRing ι} (hf : f ∈ Geo.mCoordIdeal fun p => e (ρ p)) (ε : A →+* ℂ) (t : K → ℂ) :
    eval (fun p => t p.1 * ε (ρ p)) (MvPolynomial.map (Int.castRingHom ℂ) f) = 0 := by sorry
