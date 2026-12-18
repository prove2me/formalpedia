-- Prove2me | Theorems.hex_ea.hex_34.Thm_DynApproxIdx_Main_static_errata_descriptor_lce
-- name    : DynApproxIdx.Main.static_errata_descriptor_lce
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:36:08.655745+00:00
-- url     : https://prove2.me/theorems/ea345b13-28d1-51b4-9700-b0d3cde08e84
-- title:
--   Exact LCE and positional access on corrected descriptors
-- statement:
--   The valid descriptor walk computes the common prefix with at most one combined LCE or letter probe per inner iteration and at most the total number of segments in inner iterations. A positional read needs at most one letter probe. Clamping arbitrary spans preserves spelling and yields an unconditional LCE bound.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_37.hex_17.Def_DynApproxIdx_Main_StaticDescriptorWalk
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE

theorem DynApproxIdx.Main.static_errata_descriptor_lce :
  (∀ (src : ℕ → List ℕ) (D E : Desc), Desc.Valid src D → Desc.Valid src E →
    lceD src D E = lcp (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (walkC src D E).cost.iter ≤ D.length + E.length ∧
    (walkC src D E).cost.outer ≤ D.length ∧
    (walkC src D E).cost.len = 0 ∧
    (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter) ∧
  (∀ (src : ℕ → List ℕ) (D : Desc) (i : ℕ), Desc.Valid src D →
    (descAt src D i).1 = (Desc.word src D)[i]?) ∧
  (∀ (src : ℕ → List ℕ) (D : Desc) (i : ℕ),
    (descAt src D i).2.letter ≤ 1 ∧ (descAt src D i).2.lce = 0 ∧
    (descAt src D i).2.len = 0 ∧ (descAt src D i).2.outer = 0 ∧
    (descAt src D i).2.iter ≤ D.length) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (lceG src D E).val = lcp (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (lceG src D E).cost.len ≤ D.length + E.length ∧
    (lceG src D E).cost.lce + (lceG src D E).cost.letter ≤ D.length + E.length ∧
    (lceG src D E).cost.iter + (lceG src D E).cost.outer ≤ 3 * (D.length + E.length)) := by sorry
