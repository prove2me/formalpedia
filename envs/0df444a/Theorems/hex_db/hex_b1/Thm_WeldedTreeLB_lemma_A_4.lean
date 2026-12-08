-- Prove2me | Theorems.hex_db.hex_b1.Thm_WeldedTreeLB_lemma_A_4
-- name    : WeldedTreeLB.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:05.83519+00:00
-- url     : https://prove2.me/theorems/dbb1adf8-fcb4-5b7f-9ae7-98a371a02370
-- title:
--   Lemma A.4 — exact color-word state representation
-- statement:
--   In a sector $\sigma$ arising from a color-word state: (i) $\phi\mapsto D_\phi$ is a bijection from the good placements onto the databases of $\sigma$ (those in the support of its color-word states). (ii) For one allowed anchor $X_{i,a_i}=v_i$ in each core, with $b$ the product of their indicators, $\sum_{\phi\ \mathrm{good}}\sqrt{\mu(\phi)}(Mb)(\phi)|D_\phi\rangle$ is a scalar multiple (possibly zero) of a color-word state of $\sigma$; conversely every color-word state of $\sigma$ is obtained in this way up to a nonzero scalar.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "a fixed sector" (p. 18; Appendix A) → σ : Sector n with σ.Realized (some nonzero color-word state lies in σ, and each core C_i is nonempty and connected); reason: sectors are the classes of color-word states, and their cores C_1, …, C_q are the components of the abstract core forest (p. 18); data not arising from any state, or splitting or merging components, is not a sector
--   - reading: "a placement is good if distinct ordinary components … occupy distinct blocks", with ordinary and weld edges defined "for a placement of positive µ-probability" (p. 33) → Good σ φ requires 0 < μ(φ) and that distinct ordinary components occupy distinct blocks; reason: the source defines ordinary components only for positive-probability placements; on vectors √μ·f the null placements carry no weight
--   - encoding: L²(μ) and L²(μ_i), functions of placements → vectors √μ·f in ℂ^{placements} (μ-null functions identified with 0); reason: the map f ↦ √μ·f is the isometry of L²(μ) onto its image
--   - encoding: "M_σ f = h", identifying functions on good placements with Σ_ϕ √μ(ϕ) f(ϕ)|D_ϕ⟩ (113) → iota σ (Mop σ f) = h; reason: the identification (113) made explicit
--   - encoding: "a scalar multiple of a color-word state of σ, or zero" → ∃ color-word state d of σ and z ∈ ℂ (z = 0 allowed) with the vector = z • |d⟩; reason: zero is the multiple with z = 0
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.4, p. 34

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
import Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement

namespace WeldedTreeLB

/-- **Lemma A.4** (Exact color-word state representation; arXiv:2609.26712v1, Lemma A.4, p. 34,
eq. (112)). In a sector `σ` arising from a color-word state: (i) `ϕ ↦ D_ϕ` is a bijection from the
good placements onto the databases of `σ`; (ii) for one allowed anchor `X_{i,a_i} = v_i` in each core,
with `b` the product of their indicators, `∑_{ϕ good} √μ(ϕ) (M b)(ϕ) |D_ϕ⟩` is a scalar multiple of a
color-word state of `σ` (or zero), and conversely every color-word state of `σ` is obtained in this
way up to a nonzero scalar. -/
theorem lemma_A_4 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : Sector n) (hσ : σ.Realized) :
    ((∀ φ, Good σ φ → ∃ D, Realizes σ φ D ∧ SectorDb σ D) ∧
      (∀ φ φ' D, Good σ φ → Good σ φ' → Realizes σ φ D → Realizes σ φ' D → φ = φ') ∧
      (∀ D, SectorDb σ D → ∃ φ, Good σ φ ∧ Realizes σ φ D)) ∧
    (∀ (a : (i : Fin σ.q) → Fin (σ.core i).m) (v : Fin σ.q → Om n),
      (∀ i, AllowedAnchor σ i (a i) (v i)) →
      ∃ d, IsSectorState σ d ∧ ∃ z : ℂ,
        iota σ (Mop σ (vecP σ fun φ => ∏ i, if φ i (a i) = v i then (1 : ℂ) else 0)) =
          z • ketAB d) ∧
    (∀ d, IsSectorState σ d →
      ∃ (a : (i : Fin σ.q) → Fin (σ.core i).m) (v : Fin σ.q → Om n),
        (∀ i, AllowedAnchor σ i (a i) (v i)) ∧ ∃ z : ℂ, z ≠ 0 ∧
          ketAB d = z • iota σ (Mop σ (vecP σ fun φ => ∏ i, if φ i (a i) = v i then (1 : ℂ) else 0)))
    := by sorry

end WeldedTreeLB
