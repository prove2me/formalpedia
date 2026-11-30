-- Prove2me | Theorems.hex_ee.hex_1a.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_repAvg
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.repAvg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:09.181949+00:00
-- url     : https://prove2.me/theorems/ee1a0ebf-5251-52d2-ac94-4c92cd1a361a
-- title:
--   Annihilator Quotient Finite: rep Avg
-- statement:
--   The Annihilator Quotient Finite construction uses the rep Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/RepAvg.lean#L6-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/RepAvg.lean#L6-L58

import Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
import Definitions.hex_eb.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_RepAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Matrix UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
open scoped ComplexOrder

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.repAvg :
    ∀ {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : Representation k G V) (K : Subgroup G) (χ : K →* kˣ), IsCompact (K : Set G) → IsOpen {x : K | χ x = 1} → ∀ v : V, IsOpen {g : G | ρ g v = v} → ∃ (s : Finset K), s.Nonempty ∧ ∀ (V' : Type) [AddCommGroup V'] [Module k V'] (ρ' : Representation k G V') (v' : V'), (∀ g, ρ g v = v → ρ' g v' = v') → ((s.card : k)⁻¹ • ∑ x ∈ s, (((χ x)⁻¹ : kˣ) : k) • ρ' x v') ∈ eig ρ' K χ := by sorry
