-- Prove2me | Theorems.hex_ff.hex_e7.Thm_GroundTheory_PAdicHodge_PhiModule_deg_restrict_nonneg_of_isEtale
-- name    : GroundTheory.PAdicHodge.PhiModule.deg_restrict_nonneg_of_isEtale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:36.033352+00:00
-- url     : https://prove2.me/theorems/ffe7aa4a-3e6e-5bb1-989b-cc6ed45b34a2
-- title:
--   Phi Module: deg restrict nonneg of is Etale
-- statement:
--   The Phi Module construction uses the deg restrict nonneg of is Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L381-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L381-L413

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]

theorem GroundTheory.PAdicHodge.PhiModule.deg_restrict_nonneg_of_isEtale (hψ : Robba.IsGaussScaling ψ Q) (hQ : 0 < Q)
    (hψn : ∀ u : (Robba K)ˣ, Robba.norm1 (ψ u) = Robba.norm1 (u : Robba K))
    {Ψ : M →ₛₗ[ψ] M} (hΨ : IsEtale Ψ) {N : Submodule (Robba K) M} (h : IsStable Ψ N)
    [Module.IsTorsionFree (Robba K) (M ⧸ N)] [Module.Free (Robba K) N] [Module.Finite (Robba K) N] :
    0 ≤ deg (Robba.unitOrd ψ hψn) (restrict Ψ N h) := by sorry
