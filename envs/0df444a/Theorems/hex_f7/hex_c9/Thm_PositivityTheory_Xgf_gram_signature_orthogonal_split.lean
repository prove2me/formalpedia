-- Prove2me | Theorems.hex_f7.hex_c9.Thm_PositivityTheory_Xgf_gram_signature_orthogonal_split
-- name    : PositivityTheory.Xgf.gram_signature_orthogonal_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:15:50.798486+00:00
-- url     : https://prove2.me/theorems/f7c988fa-c593-5d71-8ebb-d715a7bf3b6b
-- title:
--   Xgf: gram signature orthogonal split
-- statement:
--   The Xgf construction uses the gram signature orthogonal split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GramSignatureOrthogonalSplit.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GramSignatureOrthogonalSplit.lean#L10-L30

import Definitions.hex_ff.hex_93.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_QReInr
import Definitions.hex_6b.hex_12.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ImIMulDivSq
import Definitions.hex_03.hex_3e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GramSignatureOrthogonalSplit
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.gram_signature_orthogonal_split : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (p q : ℕ) (x : Fin p ⊕ Fin q → D.La), IsTypeFn H p q ty → p + q = D.p + D.q → LinearIndependent (𝓞 E) x → (∀ a b, sesq D (x (.inl a)) (x (.inr b)) = 0) → (∀ τ : E →+* ℂ, τ (H.rt : E) = H.rt0 → ((gramE D (x ∘ Sum.inl)).map fun a => Complex.I * τ a).PosDef ∧ (-((gramE D (x ∘ Sum.inr)).map fun a => Complex.I * τ a)).PosDef) → ∃ (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P), IsPure hP x := by sorry
