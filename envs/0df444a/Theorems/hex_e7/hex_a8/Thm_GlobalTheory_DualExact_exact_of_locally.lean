-- Prove2me | Theorems.hex_e7.hex_a8.Thm_GlobalTheory_DualExact_exact_of_locally
-- name    : GlobalTheory.DualExact.exact_of_locally
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:34.869827+00:00
-- url     : https://prove2.me/theorems/e7a84ca2-fc8d-55bb-93a4-b9f173cca5b2
-- title:
--   Dual Exact: exact of locally
-- statement:
--   The Dual Exact construction uses the exact of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSection.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSection.lean#L42-L56

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory GlobalTheory.DualExact
variable {X : Scheme.{0}}

theorem GlobalTheory.DualExact.exact_of_locally (S : ShortComplex X.Modules)
    (H : ∀ (V : X.Opens) (x : X), x ∈ V → ∃ U : X.Opens, U ≤ V ∧ x ∈ U ∧
      ∀ t : Γ(S.X₂, U), S.g.app U t = 0 → ∃ u, S.f.app U u = t) : S.Exact := by sorry
