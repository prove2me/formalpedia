-- Prove2me | Theorems.hex_fe.hex_9c.Thm_UpperTheory_V_AlgebraTools_mvPowerSeries_span_monomials
-- name    : UpperTheory.V.AlgebraTools.mvPowerSeries_span_monomials
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:16:47.338025+00:00
-- url     : https://prove2.me/theorems/fe9cd8c5-171d-5546-a71e-d47cdd285799
-- title:
--   Algebra Tools: mv Power Series span monomials
-- statement:
--   The Algebra Tools construction uses the mv Power Series span monomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/GrSpan.lean#L76-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/GrSpan.lean#L76-L145

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_b7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_GrSpan
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.mvPowerSeries_span_monomials :
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] (σ : Type) [Fintype σ] (d : σ → ℕ) (w : σ → MvPowerSeries σ Λ),
      (∀ s, w s - MvPowerSeries.X s ^ d s ∈ (IsLocalRing.maximalIdeal Λ).map (MvPowerSeries.C : Λ →+* MvPowerSeries σ Λ)) →
      Submodule.span Λ (Set.range fun α : (∀ s, Fin (d s)) =>
        Ideal.Quotient.mk (Ideal.span (Set.range w)) (∏ s, MvPowerSeries.X s ^ (α s : ℕ))) = ⊤ := by sorry
