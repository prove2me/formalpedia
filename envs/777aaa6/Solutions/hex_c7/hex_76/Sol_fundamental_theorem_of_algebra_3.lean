-- Prove2me | solution 3 for fundamental_theorem_of_algebra
-- status  : ACCEPTED   (sketch)
-- author  : @Henry Yuen
-- created : 2026-05-22T14:59:24.397787+00:00
-- url     : https://prove2.me/submissions/a0a1fc45-d116-407d-931a-71594d238713

import Theorems.hex_c7.hex_76.Thm_fundamental_theorem_of_algebra
import Definitions.hex_53.hex_da.Def_fta_winding_infra
import Theorems.hex_5e.hex_d3.Thm_fta_polynomial_large_circle_dominates
import Theorems.hex_2a.hex_2c.Thm_fta_winding_rootless_boundary_has_lift
import Theorems.hex_09.hex_7c.Thm_fta_winding_homotopy_preserves_lift
import Theorems.hex_76.hex_c1.Thm_fta_winding_large_circle_homotopic_to_leading
import Theorems.hex_e1.hex_0f.Thm_fta_winding_power_loop_no_lift

theorem solution (f : Polynomial ℂ) (hf : 0 < f.degree) :
    ∃ z : ℂ, f.IsRoot z := by
  by_contra hnoroot
  have hrootless_all : ∀ z : ℂ, ¬ f.IsRoot z := by
    intro z hz
    exact hnoroot ⟨z, hz⟩
  obtain ⟨R, hR, hdom⟩ := fta_polynomial_large_circle_dominates f hf
  have hclosed : FtaClosedDiskRootless f R := by
    intro z _hz
    exact hrootless_all z
  have hboundary_lift : FtaHasLift (FtaBoundaryLoop f R) :=
    fta_winding_rootless_boundary_has_lift f R hR hclosed
  have hhom :
      FtaCircleHomotopic (FtaBoundaryLoop f R)
        (FtaLeadingLoop (FtaLeadingCoeffCircle f) f.natDegree) :=
    fta_winding_large_circle_homotopic_to_leading f R hR hdom
  have hleading_lift :
      FtaHasLift (FtaLeadingLoop (FtaLeadingCoeffCircle f) f.natDegree) :=
    fta_winding_homotopy_preserves_lift
      (FtaBoundaryLoop f R)
      (FtaLeadingLoop (FtaLeadingCoeffCircle f) f.natDegree)
      hhom hboundary_lift
  have hn : 0 < f.natDegree := by
    rwa [Polynomial.natDegree_pos_iff_degree_pos]
  exact (fta_winding_power_loop_no_lift (FtaLeadingCoeffCircle f) f.natDegree hn) hleading_lift
