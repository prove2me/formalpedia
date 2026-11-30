-- Prove2me | Theorems.hex_ea.hex_ad.Thm_UpperTheory_V_AlgebraTools_groupRing_ker
-- name    : UpperTheory.V.AlgebraTools.groupRing_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:07.494855+00:00
-- url     : https://prove2.me/theorems/eaad01c0-d048-52e9-b854-93dd9deb0c71
-- title:
--   Algebra Tools: group Ring ker
-- statement:
--   The Algebra Tools construction uses the group Ring ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InjOfSandwich.lean#L20-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InjOfSandwich.lean#L20-L81

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_b7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_GrSpan
import Definitions.hex_a9.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InjOfSandwich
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

theorem UpperTheory.V.AlgebraTools.groupRing_ker :
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] (l : ℕ), l.Prime → (l : Λ) ∈ IsLocalRing.maximalIdeal Λ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (e : σ → ℕ) (φ : MvPowerSeries σ Λ →ₐ[Λ] MonoidAlgebra Λ (∀ s, Multiplicative (ZMod (l ^ e s)))), (∀ s : σ, φ (1 + MvPowerSeries.X s) = MonoidAlgebra.of Λ (∀ s, Multiplicative (ZMod (l ^ e s))) (Pi.mulSingle s (Multiplicative.ofAdd (1 : ZMod (l ^ e s))))) → Function.Surjective φ →
      RingHom.ker φ = Ideal.span (Set.range fun s => (1 + MvPowerSeries.X s : MvPowerSeries σ Λ) ^ l ^ e s - 1) := by sorry
