-- Prove2me | Theorems.hex_e2.hex_1c.Thm_GlobalTheory_LocM_IsPiece_exists_eq_mul
-- name    : GlobalTheory.LocM.IsPiece.exists_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:41:39.163636+00:00
-- url     : https://prove2.me/theorems/e21c53cf-5d5a-5d7b-9e4b-6686e14f085e
-- title:
--   Is Piece: exists eq mul
-- statement:
--   The Is Piece construction uses the exists eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIvDOfDefinite.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIvDOfDefinite.lean#L126-L130

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_Ex_OneGenBasis_exists_eq_mul
import Theorems.hex_84.hex_fb.Thm_GlobalTheory_PrimSec_exists_eq_mul
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_SmallExtLift_exists_eq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E))
  {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] {m : ℕ}
variable {H φ}

theorem GlobalTheory.LocM.IsPiece.exists_eq_mul {N M : ℕ} (hM : M ≠ 0) {γ : Fin m → levelForms H M X}
    {ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (h : IsPiece H φ N (fun i => γ i) ℓ) (i : Fin m) :
    ∃ z : ℤ, N * φ.evalZ (γ i : LinearMap.BilinForm ℤ X) = M * z := by sorry
