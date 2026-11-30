-- Prove2me | Theorems.hex_dd.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_FD_EigenframeMatrices_eps_sq
-- name    : ReciprocityTheory.ChartRestriction.G.FD.EigenframeMatrices.eps_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:48:03.707751+00:00
-- url     : https://prove2.me/theorems/dd7c2960-691f-4ccf-8b4e-f67571c578e3
-- title:
--   Eigenframe Matrices: eps sq
-- statement:
--   The Eigenframe Matrices construction uses the eps sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/MmatUnitary.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/MmatUnitary.lean#L19-L21

import Definitions.hex_19.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PerpSpanRight
import Definitions.hex_de.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MmatUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EigenframeMatrices
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramSchmidtSelfImaginary
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ}
  (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) {n : ℕ} (p : ℕ) (f g : Fin n → Fin r → ℂ)

theorem ReciprocityTheory.ChartRestriction.G.FD.EigenframeMatrices.eps_sq (k : Fin n) : eps p k * eps p k = 1 := by sorry
