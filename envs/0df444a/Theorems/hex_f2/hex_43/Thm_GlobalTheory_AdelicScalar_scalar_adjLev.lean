-- Prove2me | Theorems.hex_f2.hex_43.Thm_GlobalTheory_AdelicScalar_scalar_adjLev
-- name    : GlobalTheory.AdelicScalar.scalar_adjLev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:33.191113+00:00
-- url     : https://prove2.me/theorems/f2434995-3cfa-584b-a0ba-c2589ababd5f
-- title:
--   Adelic Scalar: scalar adj Lev
-- statement:
--   The Adelic Scalar construction uses the scalar adj Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearLift.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearLift.lean#L103-L119

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdelicScalar.scalar_adjLev {Pg : Finset (Pl D.host.E)} {r : ℕ} (P : LevelP Pg r ℂ) {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (th : X →ₗ[ℂ] Y) (U : Submodule ℂ Y) (hU : U ≠ ⊥) (a : ℝ) (E : ℂ) (ha : 0 < a * ‖E‖)
    (h : ∀ y ∈ U, ∀ y', inner ℂ (LinearMap.adjoint th y) (LinearMap.adjoint th y') =
      (((((Nat.card P.H : ℕ) : ℝ) * a : ℝ) : ℂ) * E) * inner ℂ y y') :
    ∀ y ∈ U, th (adjLev P th y) = ((a * ‖E‖ : ℝ) : ℂ) • y := by sorry
