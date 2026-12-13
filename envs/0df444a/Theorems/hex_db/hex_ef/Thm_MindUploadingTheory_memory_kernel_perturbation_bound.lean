-- Prove2me | Theorems.hex_db.hex_ef.Thm_MindUploadingTheory_memory_kernel_perturbation_bound
-- name    : MindUploadingTheory.memory_kernel_perturbation_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:02:37.106129+00:00
-- url     : https://prove2.me/theorems/dbefea3d-6067-5c1b-a66d-1d3f510e7715
-- title:
--   Kernel error gives a quantitative finite-horizon output bound
-- statement:
--   For two scalar Volterra solutions with common Lipschitz F and G, finite-horizon kernel L1 error delta, kernel L1 norm B, bounded G on the approximate path, forcing mismatch r and initial mismatch e0, the stated Gronwall-type bound holds at every time in [0,T]. Both solutions and every integrand are explicitly continuous.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
open scoped BigOperators

namespace MindUploadingTheory

theorem memory_kernel_perturbation_bound
    (F G K Kh eta etah z zh : ℝ → ℝ)
    (T LF LG B M delta r e0 : ℝ)
    (hT : 0 ≤ T) (hLF : 0 ≤ LF) (hLG : 0 ≤ LG) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hd : 0 ≤ delta) (hr : 0 ≤ r) (he0 : 0 ≤ e0)
    (hF : Continuous F) (hG : Continuous G)
    (hK : Continuous K) (hKh : Continuous Kh)
    (heta : Continuous eta) (hetah : Continuous etah)
    (hz : Continuous z) (hzh : Continuous zh)
    (hFl : ∀ x y, |F x - F y| ≤ LF * |x-y|)
    (hGl : ∀ x y, |G x - G y| ≤ LG * |x-y|)
    (hKb : ∫ s in (0:ℝ)..T, |K s| ≤ B)
    (hKd : ∫ s in (0:ℝ)..T, |K s - Kh s| ≤ delta)
    (hGb : ∀ t ∈ Set.Icc 0 T, |G (zh t)| ≤ M)
    (her : ∀ t ∈ Set.Icc 0 T, |eta t - etah t| ≤ r)
    (hinit : |z 0 - zh 0| ≤ e0)
    (hzEq : ∀ t ∈ Set.Icc 0 T,
      z t = z 0 + ∫ s in (0:ℝ)..t,
        (F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s))
    (hzhEq : ∀ t ∈ Set.Icc 0 T,
      zh t = zh 0 + ∫ s in (0:ℝ)..t,
        (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s)) :
    ∀ t ∈ Set.Icc 0 T,
      |z t - zh t| ≤ (e0 + (M*delta+r)*t) * Real.exp ((LF+LG*B)*t) := by sorry

end MindUploadingTheory
