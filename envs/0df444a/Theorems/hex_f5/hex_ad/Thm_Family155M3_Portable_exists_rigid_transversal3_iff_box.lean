-- Prove2me | Theorems.hex_f5.hex_ad.Thm_Family155M3_Portable_exists_rigid_transversal3_iff_box
-- name    : Family155M3.Portable.exists_rigid_transversal3_iff_box
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-05T10:29:07.952293+00:00
-- url     : https://prove2.me/theorems/f5adc464-3564-5752-96a7-e848638f5ea4
-- title:
--   Reduction to a finite box
-- statement:
--   Show that unrestricted lifts exist exactly when lifts exist whose offset coordinates all lie in $[0,25]$. The forward direction would make the full question amenable to a finite search.
-- source:
--   OpenAI, A translational tile with no fully periodic tiling in dimension three, §7, Lemma geom:random-representatives, specialized to m=3. Finite-box argument in the Family 155 math-research packet accompanying https://github.com/piiiico/openai-math-counterexamples/pull/63

import Definitions.hex_24.hex_85.Def_Family155M3_ResidueTransversal

namespace Family155M3.Portable

theorem exists_rigid_transversal3_iff_box :
    (∃ t : Residue3 3 → Lattice 3, (∀ v, residueMod 3 (t v) = v) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧ t v - t u = d) ↔
    ∃ h : Residue3 3 → Lattice 3, (∀ v i, 0 ≤ h v i ∧ h v i ≤ 25) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧
          (fun i => can v i + 3 * h v i) - (fun i => can u i + 3 * h u i) = d := by
  sorry

end Family155M3.Portable
