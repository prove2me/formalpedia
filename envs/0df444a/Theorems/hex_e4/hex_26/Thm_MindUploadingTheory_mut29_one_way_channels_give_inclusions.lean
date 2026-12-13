-- Prove2me | Theorems.hex_e4.hex_26.Thm_MindUploadingTheory_mut29_one_way_channels_give_inclusions
-- name    : MindUploadingTheory.mut29_one_way_channels_give_inclusions
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:44:24.013492+00:00
-- url     : https://prove2.me/theorems/e426bbe4-defd-53b3-ae1a-b7b110bfa944
-- title:
--   C02: one-way channels preserve abilities by inclusion
-- statement:
--   A differentiable state map and a continuous forward control map satisfying the vector-field compatibility condition carry viable states and finite-time reachable initial states into their counterparts. No inverse map is assumed, so equality is not asserted.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C02 and C02-L1/L2. The selected class is continuous open-loop controls on real normed vector spaces with global well-posedness. The coordinate-change conditions are sufficient conditions proved from derivatives, not an assumed correspondence of complete trajectories.

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut29_one_way_channels_give_inclusions {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace U] [TopologicalSpace V]
    (f : E → U → E) (g : F → V → F)
    (ψ : E → F) (ρ : U → V) (Dψ : E → E →L[ℝ] F)
    (hψ : ∀ b, HasFDerivAt ψ (Dψ b) b) (hρ : Continuous ρ)
    (hfield : ∀ b u, Dψ b (f b u) = g (ψ b) (ρ u))
    (K G : Set E) (T : ℝ) :
    ψ '' MUT_ViabilityKernel f K ⊆ MUT_ViabilityKernel g (ψ '' K) ∧
    ψ '' MUT_ReachAt f G T ⊆ MUT_ReachAt g (ψ '' G) T := by sorry

end MindUploadingTheory
