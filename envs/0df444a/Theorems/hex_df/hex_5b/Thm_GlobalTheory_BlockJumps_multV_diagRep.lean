-- Prove2me | Theorems.hex_df.hex_5b.Thm_GlobalTheory_BlockJumps_multV_diagRep
-- name    : GlobalTheory.BlockJumps.multV_diagRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:05:45.43305+00:00
-- url     : https://prove2.me/theorems/df5b8160-fb2d-596e-9716-98bb97729f28
-- title:
--   Block Jumps: mult V diag Rep
-- statement:
--   The Block Jumps construction uses the mult V diag Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsJumpMultiset.lean#L222-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsJumpMultiset.lean#L222-L234

import Mathlib
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankAddOfBiprod
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDRAndDdRLeFilZeroOfTwist
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockJumps
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount GlobalTheory.HTW.SumJumps GlobalTheory.Cmp.SmallJumps
open ReciprocityTheory.Gal (cycZ)
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem GlobalTheory.BlockJumps.multV_diagRep (hF : IsField BdR) [FiniteDimensional Qp LL] {t : ℕ} (χ : Fin t → G →* LLˣ)
    (τ : K →ₐ[Qp] LL) (a : ℤ) :
    multV PD (diagRep χ) τ a = ∑ c, multV PD (charRep (χ c)) τ a := by sorry
