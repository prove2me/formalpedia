-- Prove2me | Theorems.hex_dc.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_ja_restJ
-- name    : Formalism.MainNotions.G.LatticeSystems.ja_restJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:52:43.708136+00:00
-- url     : https://prove2.me/theorems/dc364111-1be3-420c-a971-c383889c23a6
-- title:
--   Lattice Systems: ja rest J
-- statement:
--   The Lattice Systems construction uses the ja rest J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4300-L4388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4300-L4388

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.ja_restJ (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) (v0 : Fin G.P.nV) (h2 : G.FinClasses) (hE : JEquiv G) (hD : JDelta G)
    (hL : JLocal G t B Dd κ) (hR : JRank G) (hκ : ∀ v ∈ B, 0 ≤ κ v) :
    ∃ C : Finset G.Fn, (↑C : Set G.Fn) ⊆ latSys G t (vertexLabel B) ∧
      (C.card : ℝ) ≤ (∏ v ∈ B, κ v) * (G.dna : ℝ) ∧
      ∀ x ∈ latSys G t (vertexLabel B), (p : G.O) ^ (Dd + 1) • x ∈
        (⨆ v ∈ B, Submodule.span G.O
          (G.yv v '' (latSys G t (Function.update (vertexLabel B) v Slot.ball) : Set G.Fn))) ⊔
          Submodule.span G.O (↑C : Set G.Fn) := by sorry
