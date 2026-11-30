-- Prove2me | Theorems.hex_ee.hex_d2.Thm_UpperTheory_Dv_CoinvFin_isAdmissible_orb
-- name    : UpperTheory.Dv.CoinvFin.isAdmissible_orb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:48.598949+00:00
-- url     : https://prove2.me/theorems/eed2ea66-12c7-4d68-8d19-cdb41605eecd
-- title:
--   Coinv Fin: is Admissible orb
-- statement:
--   The Coinv Fin construction uses the is Admissible orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L100-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L100-L138

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.Dv.CoinvFin.isAdmissible_orb (π : Representation ℂ G V) (ρ : Representation ℂ G W) (hπ : IsAdmissible π) (f : W)
    (hf : f ∈ ⨆ (T : V →ₗ[ℂ] W) (_ : ∀ g, T ∘ₗ π g = ρ g ∘ₗ T), LinearMap.range T) :
    IsAdmissible (sub ρ (orb ρ f) (orb_stable ρ f)) := by sorry
