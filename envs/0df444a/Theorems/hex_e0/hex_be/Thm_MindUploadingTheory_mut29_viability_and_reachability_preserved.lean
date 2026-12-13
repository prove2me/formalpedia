-- Prove2me | Theorems.hex_e0.hex_be.Thm_MindUploadingTheory_mut29_viability_and_reachability_preserved
-- name    : MindUploadingTheory.mut29_viability_and_reachability_preserved
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:44:35.3704+00:00
-- url     : https://prove2.me/theorems/e0be6ce0-03ac-5018-9324-64c1a972c7d3
-- title:
--   C02: bidirectional channels preserve viability and reachability exactly
-- statement:
--   Under global well-posedness of the original model, a nonempty control-value space, an invertible differentiable state transformation and a bidirectional continuous control-value transformation satisfying derivative compatibility, the transformed system is globally well-posed and has exactly the image viability kernel, fixed-time reachability sets and finite-time reachable-initial set. Safety and target sets are transformed by the same state map.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C02 and C02-L1/L2. The selected class is continuous open-loop controls on real normed vector spaces with global well-posedness. The coordinate-change conditions are sufficient conditions proved from derivatives, not an assumed correspondence of complete trajectories.

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut29_viability_and_reachability_preserved {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace U] [TopologicalSpace V]
    (f : E → U → E) (g : F → V → F)
    (ψ : E ≃ₜ F) (ρ : U ≃ₜ V)
    (Dψ : E → E →L[ℝ] F) (Dinv : F → F →L[ℝ] E)
    (hψ : ∀ b, HasFDerivAt (fun x => ψ x) (Dψ b) b)
    (hinv : ∀ b, HasFDerivAt (fun x => ψ.symm x) (Dinv b) b)
    (hfield : ∀ b u, Dψ b (f b u) = g (ψ b) (ρ u))
    [Nonempty U] (hwell : MUT_ControlWellPosed f) (K G : Set E) :
    MUT_ControlWellPosed g ∧
    MUT_ViabilityKernel g (ψ '' K) = ψ '' MUT_ViabilityKernel f K ∧
    (∀ T : ℝ, MUT_ReachAt g (ψ '' G) T = ψ '' MUT_ReachAt f G T) ∧
    MUT_ReachableInitial g (ψ '' G) = ψ '' MUT_ReachableInitial f G := by sorry

end MindUploadingTheory
