-- Prove2me | Theorems.hex_e0.hex_1b.Thm_GlobalTheory_LatChain_triMod_of_cross
-- name    : GlobalTheory.LatChain.triMod_of_cross
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:23.033994+00:00
-- url     : https://prove2.me/theorems/e01bc730-6d3a-5934-9271-a632a6f9c258
-- title:
--   Lat Chain: tri Mod of cross
-- statement:
--   The Lat Chain construction uses the tri Mod of cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentOfCrossWithBoundedInverse.lean#L24-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentOfCrossWithBoundedInverse.lean#L24-L72

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverseStatement
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.triMod_of_cross (R : Subring K) (p : K) (k a : ℕ) (hs : Small R (p ^ (k + 1 + a))) (hp : p ∈ R)
    (P Q Mx Mx' Mz Mz' : Matrix (Fin N) (Fin N) K) (hPQ : P * Q = 1)
    (hP : p ^ a • P ∈ R.matrix) (hQ : p ^ a • Q ∈ R.matrix)
    (hMx : Fr R Mx) (hMx' : Fr R Mx') (hMz : Fr R Mz) (hMz' : Fr R Mz') (d₁ d₂ d₃ : Fin N → K)
    (H₁ : TriMod R (p ^ (k + 1 + 3 * a)) (Mz'⁻¹ * P * Mx) d₁)
    (H₂ : TriMod R (p ^ (k + 1 + 3 * a)) (Mz'⁻¹ * P * Mz) d₂)
    (H₃ : TriMod R (p ^ (k + 1 + 3 * a)) (Mx'⁻¹ * P * Mz) d₃) :
    TriMod R (p ^ (k + 1)) (Mx⁻¹ * Mz) (fun i => (d₁ i)⁻¹ * d₂ i) ∧
      TriMod R (p ^ (k + 1)) (Mx'⁻¹ * Mz') (fun i => d₃ i * (d₂ i)⁻¹) := by sorry
