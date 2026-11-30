-- Prove2me | Theorems.hex_e3.hex_37.Thm_UpperTheory_V_Alg_kill_loc
-- name    : UpperTheory.V.Alg.kill_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:50.625225+00:00
-- url     : https://prove2.me/theorems/e3377809-aedb-50ed-99ca-1bbc248111fe
-- title:
--   Alg: kill loc
-- statement:
--   The Alg construction uses the kill loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/KillLoc.lean#L436-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/KillLoc.lean#L436-L573

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_f8.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSmall
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KillLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory.V.Alg.KillLoc

theorem UpperTheory.V.Alg.kill_loc :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (ι X : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup X] (w : ι → X) (Φ : FormData O w), IsUnit (2 : O) → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (rbar : Γ →* Matrix ι ι (ResidueField O)) (r0 : Lift O rbar O) (hbar : Φ.Normalises rbar), Φ.Normalises r0.hom → ∀ (N : Subgroup Γ) [N.Normal], (∀ n ∈ N, r0.hom n = 1) →
      (∀ (j : X) (κ : Γ × Γ → Φ.gw (ResidueField O) j), IsLocallyConstant κ → (∀ s t u, FormData.adRep hbar j s (κ (t, u)) + κ (s, t * u) = κ (s * t, u) + κ (s, t)) →
        (∀ s t, ∀ n ∈ N, ∀ n' ∈ N, κ (s * n, t * n') = κ (s, t)) → ∃ a : Γ → Φ.gw (ResidueField O) j, IsLocallyConstant a ∧ (∀ s, ∀ n ∈ N, a (s * n) = a s) ∧ dOne (FormData.adRep hbar j) a = κ) →
      Φ.IsLocCond r0.hom N (killCond rbar N) := by sorry
