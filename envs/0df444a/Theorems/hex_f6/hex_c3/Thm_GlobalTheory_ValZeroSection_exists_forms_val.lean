-- Prove2me | Theorems.hex_f6.hex_c3.Thm_GlobalTheory_ValZeroSection_exists_forms_val
-- name    : GlobalTheory.ValZeroSection.exists_forms_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:18:51.047935+00:00
-- url     : https://prove2.me/theorems/f6c34a41-0ff5-51ab-8da0-a2417541bf13
-- title:
--   Val Zero Section: exists forms val
-- statement:
--   The Val Zero Section construction uses the exists forms val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CurveSectionStatement.lean#L96-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CurveSectionStatement.lean#L96-L152

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection

theorem GlobalTheory.ValZeroSection.exists_forms_val {P C Wt : Type} [Finite P] (Ω : C → Type) [∀ Z, Field (Ω Z)] (Zc : P → C) (Tt : P → CDVR)
    (ι : ∀ ζ, Ω (Zc ζ) →+* (Tt ζ).Fr) (M : Wt → Type) (e : ∀ Z w, M w → Ω Z) (ev : ∀ ζ w, M w → (Tt ζ).Fr)
    (h1 : ∀ ζ, ∃ a, vV (Tt ζ).V (ι ζ a) = 1)
    (h2 : ∀ ζ w F, e (Zc ζ) w F = 0 → ev ζ w F = 0)
    (h3 : ∀ ζ w F F', ι ζ (e (Zc ζ) w F) * ev ζ w F' = ι ζ (e (Zc ζ) w F') * ev ζ w F)
    (h4 : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' → ∃ w F F', ev ζ w F' ≠ 0 ∧ ev ζ' w F' ≠ 0 ∧
      nval (Tt ζ).V 1 (ev ζ w F') < nval (Tt ζ).V 1 (ev ζ w F) ∧
      nval (Tt ζ').V 1 (ev ζ' w F') < nval (Tt ζ').V 1 (ev ζ' w F - ev ζ' w F'))
    (L : ℕ → Wt) (hL : ∀ ζ k, ∃ u : M (L k), ev ζ _ u ≠ 0)
    (hR : ∀ a : ∀ Z, Ω Z, ∃ k, ∃ p q : M (L k), ∀ ζ, e (Zc ζ) _ q ≠ 0 ∧ e (Zc ζ) _ p = a (Zc ζ) * e (Zc ζ) _ q)
    (n : P → ℤ) :
    ∃ k, ∃ p q : M (L k), ∀ ζ, ev ζ _ p ≠ 0 ∧ ev ζ _ q ≠ 0 ∧
      vV (Tt ζ).V (ev ζ _ p) + n ζ = vV (Tt ζ).V (ev ζ _ q) := by sorry
