-- Prove2me | Theorems.hex_eb.hex_ca.Thm_GlobalTheory_DiffSpan_exists_fibre
-- name    : GlobalTheory.DiffSpan.exists_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:12.190412+00:00
-- url     : https://prove2.me/theorems/ebca604c-e742-58bf-8d28-cb2645dc45dd
-- title:
--   Diff Span: exists fibre
-- statement:
--   The Diff Span construction uses the exists fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ISupRangeDifferentialEqTopOfJointlyOnto.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ISupRangeDifferentialEqTopOfJointlyOnto.lean#L71-L88

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ac.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.DiffSpan

theorem GlobalTheory.DiffSpan.exists_fibre (hU : ThetaUnifAV) (hB : Out.PolBaseChangeSt) {K : Type} [Field K] (σ : K →+* ℂ)
    (P : Out.PolAV (Sp K)) {v : Fin P.g → (epsR K ⟶ P.A)} (hv : IsLieBasis v) :
    ∃ (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ P.A.left) (v' : Fin P.g → (epsR ℂ ⟶ Q.A)) (u : HolUnif Q.A Q.L Q.g)
      (W : Fin P.g → Fin Q.g → ℂ), IsPolFibre σ P Q ψ ∧ (∀ i, IsTangent (v' i)) ∧ (∀ i, IsVecOver σ ψ (v i) (v' i)) ∧
      (∀ x, IsTangent x → ∃! w, u.IsDiff w x) ∧ (∀ w, ∃! x, IsTangent x ∧ u.IsDiff w x) ∧
      (∀ i, u.IsDiff (W i) (v' i)) ∧ Function.Bijective (Fintype.linearCombination ℂ W) := by sorry
