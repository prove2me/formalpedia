-- Prove2me | Theorems.hex_f0.hex_78.Thm_UpperTheory_V_Ws_Chain_levi
-- name    : UpperTheory.V.Ws.Chain.levi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:32:30.128417+00:00
-- url     : https://prove2.me/theorems/f0785836-a62e-5113-802d-b422bd7912de
-- title:
--   Chain: levi
-- statement:
--   The Chain construction uses the levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/LvSmulOne.lean#L103-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/LvSmulOne.lean#L103-L187

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_3e.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_LvSmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory.V.Ws.Chain.Levi

theorem UpperTheory.V.Ws.Chain.levi :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k] (a : O →+* k),
      (∀ v, ∀ s ∈ Φ.Mu v, s ∈ Φ.Gv v) → ∀ c : PD Φ.ι Γ k, Φ.IsRes a c → Supp nM c.r →
      ∃ c' : PD Φ.ι Γ k, Φ.IsRes a c' ∧ Supp {-wAl} c'.r ∧ (∀ v, SuppM {-wAl} (c'.n v)) ∧ c'.SameAl c := by sorry
