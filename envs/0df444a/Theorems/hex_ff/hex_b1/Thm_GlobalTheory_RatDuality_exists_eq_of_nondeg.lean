-- Prove2me | Theorems.hex_ff.hex_b1.Thm_GlobalTheory_RatDuality_exists_eq_of_nondeg
-- name    : GlobalTheory.RatDuality.exists_eq_of_nondeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:10:25.070209+00:00
-- url     : https://prove2.me/theorems/ffb1919c-bb67-5148-be4f-8e3772c9c68e
-- title:
--   Rat Duality: exists eq of nondeg
-- statement:
--   The Rat Duality construction uses the exists eq of nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalLocalDualityOfLocalTateDuality.lean#L211-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalLocalDualityOfLocalTateDuality.lean#L211-L285

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality

theorem GlobalTheory.RatDuality.exists_eq_of_nondeg {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {A W : Type} [AddCommGroup A] [Module O A] [AddCommGroup W] [Module O W]
    (Φ : A →ₗ[O] W →ₗ[O] FractionRing O) (hA : ∀ c : O, c ≠ 0 → ∀ a : A, ∃ a', c • a' = a)
    (M : Submodule O W) (hM : M.FG) (hW : ∀ w : W, ∃ c : O, c ≠ 0 ∧ c • w ∈ M)
    (hnd : ∀ w, (∀ a, Φ a w = 0) → w = 0) (f : W →ₗ[O] FractionRing O) :
    ∃ a, ∀ w, Φ a w = f w := by sorry
