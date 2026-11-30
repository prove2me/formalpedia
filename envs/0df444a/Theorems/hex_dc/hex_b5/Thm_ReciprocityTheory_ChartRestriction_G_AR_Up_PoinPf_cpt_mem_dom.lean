-- Prove2me | Theorems.hex_dc.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_mem_dom
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.cpt_mem_dom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:44:45.033898+00:00
-- url     : https://prove2.me/theorems/dcb5ee06-ab8b-454e-9e5d-949b4c31bb84
-- title:
--   Poin Pf: cpt mem dom
-- statement:
--   The Poin Pf construction uses the cpt mem dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PoinStatementPfD.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/PoinStatementPfD.lean#L140-L147

import Definitions.hex_66.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfC
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.cpt_mem_dom (X : Data E r) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (hxo : IsOrth X x) {w : V (nd X)}
    (h1 : ∀ τ, (mat (nmat X w) τ).det ≠ 0)
    (h2 : ∀ τ, ∀ i : Fin (r + 1), 0 < psgn X.p0 i * (lminor (Gw X w τ) i).re) :
    cpt X x w ∈ X.dom := by sorry
