-- Prove2me | Theorems.hex_ee.hex_80.Thm_GlobalTheory_Mem_DetClass_exists_approx_of_eq_tmul
-- name    : GlobalTheory.Mem.DetClass.exists_approx_of_eq_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:49:19.090128+00:00
-- url     : https://prove2.me/theorems/ee8033c4-451f-510f-b1e6-346490f24dee
-- title:
--   Det Class: exists approx of eq tmul
-- statement:
--   The Det Class construction uses the exists approx of eq tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L235-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L235-L255

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem GlobalTheory.Mem.DetClass.exists_approx_of_eq_tmul (ι : AfE F L ≃+* FiniteAdeleRing (𝓞 L) L)
    (h1 : ∀ x : L, ι (x ⊗ₜ[F] 1) = algebraMap L _ x)
    (h2 : ∀ z, z ∈ RInt F L ↔ ∀ Q : HeightOneSpectrum (𝓞 L), Valued.v (ι z Q) ≤ 1)
    (a : Ideles L) (t : FiniteAdeleRing (𝓞 F) F)
    (ha : (a : AdeleRing (𝓞 L) L).2 = ι (1 ⊗ₜ[F] t)) (N : ℕ) (hN : 0 < N) :
    ∃ k : F, ∀ P, Valued.v (compAt P a - algebraMap L _ (algebraMap F L k)) ≤
      Valued.v (N : P.adicCompletion L) := by sorry
