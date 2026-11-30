-- Prove2me | Theorems.hex_e5.hex_87.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_adj__852889ffffc4
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_adj__852889ffffc4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:02.526769+00:00
-- url     : https://prove2.me/theorems/e587afef-4d3d-5374-9f01-efc5e13cb0ab
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists adj  852889ffffc4: P2 M Fubini Study Chow Height Formula  Adr exists adj  852889ffffc4
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists adj  852889ffffc4 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists adj  852889ffffc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L117-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L117-L158

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_73.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdjOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_adj__852889ffffc4 (S : Thick (dp0 R) s) (hS : InN κ S) (d n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Thick (dp0 R) s) (i : S ⟶ P) (y : Fin d → P.B), InN κ P ∧ IsLev P.δ n ∧ (∀ k, y k ∈ P.J) ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V) (z : Fin d → V.B), (∀ k, z k ∈ V.J) →
        ∃! ψ : P ⟶ V, i ≫ ψ = φ ∧ ∀ k, ψ.φ (y k) = z k := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_adj'» := P2M_FubiniStudyChowHeightFormula__Adr_exists_adj__852889ffffc4
