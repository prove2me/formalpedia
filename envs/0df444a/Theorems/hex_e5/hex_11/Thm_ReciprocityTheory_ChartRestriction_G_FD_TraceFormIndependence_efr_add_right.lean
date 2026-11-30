-- Prove2me | Theorems.hex_e5.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceFormIndependence_efr_add_right
-- name    : ReciprocityTheory.ChartRestriction.G.FD.TraceFormIndependence.efr_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T14:13:42.450193+00:00
-- url     : https://prove2.me/theorems/e51178db-ee2b-4a19-ac2a-acf6663497ad
-- title:
--   Trace Form Independence: efr add right
-- statement:
--   The Trace Form Independence construction uses the efr add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/TraceFormIndependence.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/TraceFormIndependence.lean#L62-L67

import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_33.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TraceFormIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.TraceFormIndependence
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.FD.TraceFormIndependence.efr_add_right (X : Data E r) (v w w' : X.Ψ → Fin r → ℂ) :
    efr X v (w + w') = efr X v w + efr X v w' := by sorry
