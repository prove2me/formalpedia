-- Prove2me | Theorems.hex_f1.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_T0_MHF_psiB_eq_of_hom
-- name    : ReciprocityTheory.ChartRestriction.G.T0.MHF.psiB_eq_of_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:37:01.106977+00:00
-- url     : https://prove2.me/theorems/f1ef03db-4456-4f14-a936-d4c99507329c
-- title:
--   MHF: psi B eq of hom
-- statement:
--   The MHF construction uses the psi B eq of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/CoeffPsiBNeZero.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/CoeffPsiBNeZero.lean#L38-L43

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_0c.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CoeffPsiBNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.T0.MHF
open MvPolynomial ReciprocityTheory.MultiplicativeHeights
variable {K : Type*} [Field K] {B n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.T0.MHF.psiB_eq_of_hom (b : Fin B) (δ : ℕ) (f : MvPolynomial (Fin B × Fin n) K)
    (hf : ∀ s ∈ f.support, bw b s = δ) : psiB b f = Polynomial.C f * Polynomial.X ^ δ := by sorry
