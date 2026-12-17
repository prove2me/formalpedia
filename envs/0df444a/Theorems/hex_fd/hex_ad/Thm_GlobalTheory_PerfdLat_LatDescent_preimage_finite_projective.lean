-- Prove2me | Theorems.hex_fd.hex_ad.Thm_GlobalTheory_PerfdLat_LatDescent_preimage_finite_projective
-- name    : GlobalTheory.PerfdLat.LatDescent.preimage_finite_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:24.355272+00:00
-- url     : https://prove2.me/theorems/fdade0ee-6e52-58cb-b562-ec565d9e15f2
-- title:
--   Lat Descent: preimage finite projective
-- statement:
--   The Lat Descent construction uses the preimage finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageFiniteProjective.lean#L50-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageFiniteProjective.lean#L50-L133

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjective
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjectiveStatement
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtensionStatement
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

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

theorem GlobalTheory.PerfdLat.LatDescent.preimage_finite_projective : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] (S : CycPerfd p) [Algebra A S.R] (e : AdicCompletion (Ideal.span {(p : A)}) A ≃+* S.R),
    (∀ a, e (algebraMap A _ a) = algebraMap A S.R a) → ∀ (G : PDivGroup p S.R) (c : ConstTate (eps S) G) (n : ℕ)
    (L : Submodule A (Fin G.height → A)), (∀ x, x ∈ L ↔ piMap (algebraMap A S.R) _ x ∈ H D c n) →
    Module.Finite A L ∧ Module.Projective A L ∧ (∀ x : Fin G.height → A, (p : A) • x ∈ L) ∧
    Submodule.span S.R (piMap (algebraMap A S.R) (Fin G.height) '' (L : Set (Fin G.height → A))) = H D c n := by sorry
