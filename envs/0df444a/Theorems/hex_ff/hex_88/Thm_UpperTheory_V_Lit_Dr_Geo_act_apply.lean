-- Prove2me | Theorems.hex_ff.hex_88.Thm_UpperTheory_V_Lit_Dr_Geo_act_apply
-- name    : UpperTheory.V.Lit.Dr.Geo.act_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:45.1415+00:00
-- url     : https://prove2.me/theorems/ff8892eb-57c3-5875-982e-6c3314f74f7a
-- title:
--   Geo: act apply
-- statement:
--   The Geo construction uses the act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L101-L102

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)

theorem UpperTheory.V.Lit.Dr.Geo.act_apply (q : ℕ) (γ : Γ) (w : G.Om q) (s : S) (p : V) (v : Fin q → V) :
    (G.act q γ w).1 s p v = G.ξ γ *ᵥ w.1 (G.σ γ⁻¹ s) (G.ρ γ⁻¹ p) (fun i => G.ρ γ⁻¹ (v i)) := by sorry
