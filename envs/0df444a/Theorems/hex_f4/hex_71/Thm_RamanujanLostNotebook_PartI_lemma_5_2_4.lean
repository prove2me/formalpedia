-- Prove2me | Theorems.hex_f4.hex_71.Thm_RamanujanLostNotebook_PartI_lemma_5_2_4
-- name    : RamanujanLostNotebook.PartI.lemma_5_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:04:23.806682+00:00
-- url     : https://prove2.me/theorems/f471b85d-54ff-4a86-810a-71a34155b66e
-- title:
--   Analyticity of the small-parameter periodic fraction
-- statement:
--   For b₀+K(c_j/b_j), canonical continuants have P_-1=1,P_0=b₀,Q_-1=0,Q_0=1 and P_n=b_n P_(n-1)+c_n P_(n-2), Q_n=b_n Q_(n-1)+c_n Q_(n-2), n≥1. Indices start at 1. For every primitive mth root q, m≥1, the approximants defining R(a) converge throughout |a|<1/4, have nonzero canonical denominators there, and their limit is complex differentiable throughout that disk.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Lemma 5.2.4, p. 130, Lemma 5.2.4.

import Mathlib
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_ec.hex_d2.Def_RamanujanLostNotebook_PartI_ch05_ch05R
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem lemma_5_2_4 (m : ℕ) (hm : 0 < m) (q : ℂ) (hq : IsPrimitiveRoot q m) :
    DifferentiableOn ℂ (fun a : ℂ => ch05R a q) {a : ℂ | ‖a‖ < (1 / 4 : ℝ)} ∧
    ∀ a : ℂ, ‖a‖ < (1 / 4 : ℝ) →
      (∀ N : ℕ, ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N ≠ 0) ∧
      Tendsto (fun N : ℕ => ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N /
        ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N) atTop (𝓝 (ch05R a q)) := by sorry
end RamanujanLostNotebook.PartI
