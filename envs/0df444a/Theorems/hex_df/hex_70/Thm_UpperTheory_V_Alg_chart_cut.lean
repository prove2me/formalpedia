-- Prove2me | Theorems.hex_df.hex_70.Thm_UpperTheory_V_Alg_chart_cut
-- name    : UpperTheory.V.Alg.chart_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:15.127425+00:00
-- url     : https://prove2.me/theorems/df70b21b-4cb3-5361-8557-5f21431464d0
-- title:
--   Alg: chart cut
-- statement:
--   The Alg construction uses the chart cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartCut.lean#L430-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartCut.lean#L430-L541

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_86.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.chart_cut :
    ∀ (O A X : Type) [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [AddCommGroup X] (𝒜 : X → Submodule O A) (x : A →ₐ[O] O) (τ : Type) [Fintype τ] (wt : τ → X) (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)), IsChart 𝒜 x wt φ →
      ∀ (κ : Type) [Fintype κ] (g : κ → A) (c : κ → X), (∀ i, g i ∈ 𝒜 (c i) ∧ x (g i) = 0) → LinearIndependent O (fun i => (satSq x).mkQ (g i)) →
      ∀ (A' : Type) [CommRing A'] [Algebra O A'] (p : A →ₐ[O] A') (x' : A' →ₐ[O] O), Function.Surjective p → RingHom.ker p = Ideal.span (Set.range g) → x'.comp p = x →
      ∃ (τ' : Type) (_ : Fintype τ') (wt' : τ' → X) (φ' : A' →ₐ[O] MvPowerSeries τ' (FractionRing O)), IsChart (fun j => (𝒜 j).map p.toLinearMap) x' wt' φ' ∧
        ∀ j, Nat.card {i // wt' i = j} + Nat.card {i // c i = j} = Nat.card {i // wt i = j} := by sorry
