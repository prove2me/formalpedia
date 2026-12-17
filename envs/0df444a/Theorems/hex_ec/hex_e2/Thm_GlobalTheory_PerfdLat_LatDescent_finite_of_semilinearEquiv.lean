-- Prove2me | Theorems.hex_ec.hex_e2.Thm_GlobalTheory_PerfdLat_LatDescent_finite_of_semilinearEquiv
-- name    : GlobalTheory.PerfdLat.LatDescent.finite_of_semilinearEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:13.001881+00:00
-- url     : https://prove2.me/theorems/ece28a47-1586-5cdf-a165-5861c65ae993
-- title:
--   Lat Descent: finite of semilinear Equiv
-- statement:
--   The Lat Descent construction uses the finite of semilinear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageFiniteProjective.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageFiniteProjective.lean#L38-L48

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjective
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjectiveStatement
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtensionStatement
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatDescent

theorem GlobalTheory.PerfdLat.LatDescent.finite_of_semilinearEquiv {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (φ : M ≃ₛₗ[σ] N) [Module.Finite R M] : Module.Finite S N := by sorry
